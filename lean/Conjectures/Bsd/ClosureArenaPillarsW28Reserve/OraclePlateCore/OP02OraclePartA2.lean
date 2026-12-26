import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP01OraclePartA1

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP02OraclePartA2

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.O06aOracleSpec`
- `Conjectures.Bsd.OraclePlateProof.O06bOracleBridge`
- `Conjectures.Bsd.OraclePlateProof.O06cOracleReady`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.O06aOracleSpec =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim `Oracle.Spec`, `ShelfQueue`, `Particle.Tickets`, and `Particle.Scroll`
anchored directly onto merged `Conjectures.Bsd.ShaAvArenaV2.{NSA,ShelfModel}`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/Shelf.lean (`trim_prefix`, `short`, `capture`, `Stage.next`)
- OAI/NumberTheory/RankCircuits/NSA/ShelfQueue.lean
- OAI/NumberTheory/EllipticRank/Oracle/Spec.lean
- OAI/NumberTheory/EllipticRank/Particle/Tickets.lean
- OAI/NumberTheory/EllipticRank/Particle/Scroll.lean
-/

noncomputable section O06aOracleSpec

namespace Conjectures.Bsd.OraclePlateProof

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof.Particle
open scoped Classical

/-! ## 1. `Plane` helpers on `ShaAvArenaV2.ShelfModel.Plane` -/

namespace PlaneExt

open ShelfModel.Plane

theorem trim_prefix (s : Plane.Stage) (i : Plane.Sample) :
    (Plane.trim s i).tape.flatten <+: i.tape.flatten :=
  (List.take_prefix _ _).flatten

private theorem tapeAux_flat {a b c l} (n : ℕ) :
    (Plane.tapeAux a b c l n).flatten.length = n * l.length := by
  induction n with
  | zero => simp [Plane.tapeAux]
  | succ n ih =>
    simp only [Plane.tapeAux, List.flatten_append, List.length_append, List.flatten_singleton,
      List.length_map, ih]
    simp [Nat.succ_mul]

private theorem tapeAux_length' {a b c l} (n : ℕ) :
    (Plane.tapeAux a b c l n).length = n := by
  induction n <;> simp [Plane.tapeAux, *]

private theorem tapeAux_take' {a b c l} {n m : ℕ} (h : m ≤ n) :
    (Plane.tapeAux a b c l n).take m = Plane.tapeAux a b c l m := by
  induction n, h using Nat.le_induction with
  | base => simp [List.take_of_length_le, tapeAux_length']
  | succ n h ih =>
    rw [Plane.tapeAux, List.take_append_of_le_length (by simpa [tapeAux_length']), ih]

private theorem often' {P : Plane.Sample → Prop} (y : Plane.Input)
    (h : ∀ x, y ≤ x → P (Plane.sample x)) : ∀ᶠ i in Plane.full, P i :=
  ((eventually_ge_atTop y).mono h).filter_mono (Ultrafilter.of_le _)

theorem short : ∀ᶠ i in Plane.full, i.tape.flatten.length ≤ i.budget :=
  often' (0, id, ∅, id) fun _ _ => by
    simp only [Plane.sample, tapeAux_flat]
    exact le_max_right ..

def stageNext (s : Plane.Stage) : Plane.Stage := fun n => s.at n + 1

theorem le_stageNext (s : Plane.Stage) : s ≤ stageNext s :=
  Eventually.of_forall fun _ => Nat.le_succ _

theorem capture (s : Plane.Stage) (f : Plane.Sample → Scroll) :
    ∀ᶠ i in Plane.full, f (Plane.trim s i) ∈ (Plane.trim (stageNext s) i).tape.flatten := by
  refine often' (0, (stageNext s).at, {f}, id) fun x h => ?_
  have hm : s.at x.1 + 1 ≤ x.2.1 x.1 := h.2.1 x.1
  have hf : f ∈ x.2.2.1.toList :=
    Finset.mem_toList.mpr (h.2.2.1 (Finset.mem_singleton_self _))
  have nx : (stageNext s).at x.1 = s.at x.1 + 1 := rfl
  simp only [Plane.sample, Plane.trim, nx, tapeAux_take' hm, tapeAux_take' (Nat.le_of_succ_le hm)]
  rw [Plane.tapeAux, List.flatten_append, List.flatten_singleton]
  exact List.mem_append_right _ (List.mem_map_of_mem hf)

theorem plane_stage_first_le (s : Plane.Stage) : Plane.Stage.first ≤ s :=
  Eventually.of_forall fun _ => Nat.zero_le _

theorem stage_mono_bare {s t : Plane.Stage} (h : s ≤ t) :
    ShelfModel.Stage.bare s ≤ ShelfModel.Stage.bare t := by
  refine ⟨fun x => ⟨Plane.trim s x.head, x.z⟩, ?_⟩
  filter_upwards [ShelfModel.plane (Plane.Stage.le_iff.mp h)] with w hw
  exact congrArg₂ ShelfModel.Sample.mk (Plane.trim_trim hw) rfl

theorem stage_small (j : ShelfModel.Stage) :
    ∀ᶠ w in ShelfModel.full, j.z w < max w.head.idx (horizonCount w.head.idx) := by
  filter_upwards [ShelfModel.plane (Plane.budget_ge j.exponent),
    ShelfModel.idx_ge id] with w h1 h2
  have hexp : j.exponent w.head.outer ≤ w.head.idx := h1.trans h2
  have hrc_pos : 0 < rootCount w.head.idx := rootCount_pos w.head.idx
  have hpow : rootCount w.head.idx ^ (w.head.idx + 1) ≤ max w.head.idx (horizonCount w.head.idx) := by
    have := Nat.findGreatest_spec (P := fun d => d ^ (w.head.idx + 1) ≤ max w.head.idx (horizonCount w.head.idx))
      (m := 1) (n := max w.head.idx (horizonCount w.head.idx))
      (by exact le_trans (horizonCount_pos _) (le_max_right ..))
      (by rw [one_pow]; exact le_trans (horizonCount_pos _) (le_max_right ..))
    exact this
  exact lt_of_lt_of_le (j.size w)
    ((Nat.pow_le_pow_right hrc_pos (Nat.le_succ_of_le hexp)).trans hpow)

/-! ## 2. Clean `Hy` / `Germ` transfer helpers -/

theorem germ_reidx {α : Type*} (j k : ShelfModel.Stage) (h : j ≤ k) (x : ShelfModel.Sample → α) :
    germ j x = germ k (fun s => x (Reidx.grow h s)) := by
  apply (germEquiv α).injective
  simp only [germ, Equiv.apply_symm_apply]
  exact (GermKit.g_reidx (Reidx.grow h) x).symm

theorem hyPred₂_germ_pair {α β : Type} (p : α → β → Prop)
    (i j : ShelfModel.Stage) (a : ShelfModel.Sample → α) (b : ShelfModel.Sample → β) :
    hyPred₂ p (germ i a) (germ j b) ↔
      ∀ᶠ w in ShelfModel.full, p (a (ShelfModel.trim i w)) (b (ShelfModel.trim j w)) := by
  let k := i.joint j
  have hi : i ≤ k := ShelfModel.Stage.le_joint_left i j
  have hj : j ≤ k := ShelfModel.Stage.le_joint_right i j
  let r := Reidx.grow hi
  let s := Reidx.grow hj
  rw [germ_reidx i k hi a, germ_reidx j k hj b, hyPred₂_iff]
  change (∀ᶠ w in ShelfModel.full, p (a (r (ShelfModel.trim k w))) (b (s (ShelfModel.trim k w)))) ↔ _
  refine eventually_congr ?_
  filter_upwards [r.eqv, s.eqv] with w er es
  have er' : r.run (ShelfModel.trim k w) = ShelfModel.trim i w := er
  have es' : s.run (ShelfModel.trim k w) = ShelfModel.trim j w := es
  change p (a (r.run (ShelfModel.trim k w))) (b (s.run (ShelfModel.trim k w))) ↔ _
  rw [er', es']

def hyMap₃ {α β γ δ : Type} (f : α → β → γ → δ) (a : Hy α) (b : Hy β) (c : Hy γ) : Hy δ :=
  hyMap₂ (fun x y => x y) (hyMap₂ (fun x y z => f x y z) a b) c

theorem hyMap₃_germ {α β γ δ : Type} (f : α → β → γ → δ) (j : ShelfModel.Stage)
    (a : ShelfModel.Sample → α) (b : ShelfModel.Sample → β) (c : ShelfModel.Sample → γ) :
    hyMap₃ f (germ j a) (germ j b) (germ j c) = germ j (fun s => f (a s) (b s) (c s)) := by
  simp only [hyMap₃, hyMap₂_germ]

def hyPred₃ {α β γ : Type} (p : α → β → γ → Prop) (a : Hy α) (b : Hy β) (c : Hy γ) : Prop :=
  Truth (hyMap₃ p a b c)

theorem hyPred₃_iff {α β γ : Type} (p : α → β → γ → Prop) {j : ShelfModel.Stage}
    {a : ShelfModel.Sample → α} {b : ShelfModel.Sample → β} {c : ShelfModel.Sample → γ} :
    hyPred₃ p (germ j a) (germ j b) (germ j c) ↔ ∀ᶠ s in base j, p (a s) (b s) (c s) := by
  rw [hyPred₃, Truth, hyMap₃_germ, germ, Equiv.apply_symm_apply]
  change (↑((fun s => p (a s) (b s) (c s)) ∘ ShelfModel.trim j) : Germ ShelfModel.full Prop) =
    ↑((fun _ => True) ∘ ShelfModel.trim ShelfModel.Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in ShelfModel.full, p (a (ShelfModel.trim j w)) (b (ShelfModel.trim j w)) (c (ShelfModel.trim j w)) = True) ↔
    ∀ᶠ w in ShelfModel.full, p (a (ShelfModel.trim j w)) (b (ShelfModel.trim j w)) (c (ShelfModel.trim j w))
  simp only [eq_iff_iff, iff_true]

theorem hy_quad_germ {α β γ δ : Type} (a : Hy α) (b : Hy β) (c : Hy γ) (d : Hy δ) :
    ∃ (j : ShelfModel.Stage) (x : ShelfModel.Sample → α) (y : ShelfModel.Sample → β)
      (z : ShelfModel.Sample → γ) (w : ShelfModel.Sample → δ),
      germ j x = a ∧ germ j y = b ∧ germ j z = c ∧ germ j w = d := by
  obtain ⟨j1, x1, y1, hx1, hy1⟩ := hy_pair_germ a b
  obtain ⟨j2, z2, w2, hz2, hw2⟩ := hy_pair_germ c d
  let j := j1.joint j2
  have h1 : j1 ≤ j := ShelfModel.Stage.le_joint_left j1 j2
  have h2 : j2 ≤ j := ShelfModel.Stage.le_joint_right j1 j2
  exact ⟨j, fun s => x1 (Reidx.grow h1 s), fun s => y1 (Reidx.grow h1 s),
    fun s => z2 (Reidx.grow h2 s), fun s => w2 (Reidx.grow h2 s),
    (germ_reidx j1 j h1 x1).symm.trans hx1,
    (germ_reidx j1 j h1 y1).symm.trans hy1,
    (germ_reidx j2 j h2 z2).symm.trans hz2,
    (germ_reidx j2 j h2 w2).symm.trans hw2⟩

theorem hyPred_mono {α : Type} {p q : α → Prop} {x : Hy α}
    (h : hyPred p x) (hpq : ∀ a, p a → q a) : hyPred q x := by
  obtain ⟨j, a, rfl⟩ := hy_single_germ x
  exact (hyPred_iff q).mpr (((hyPred_iff p).mp h).mono fun _ ha => hpq _ ha)

/-! ## 3. ShelfQueue (`RankCircuits/NSA/ShelfQueue.lean`) -/

def hIdx : Hy ℕ := germ ShelfModel.Stage.first fun s => s.head.idx
def hHorizonN : Hy ℕ := hyMap (fun i => max i (horizonCount i)) hIdx
def hHorizonH : Hy ℝ := hnatToReal hHorizonN

def scrolls (s : Plane.Sample) : List Scroll :=
  s.tape.flatten.map (List.take (max s.idx (horizonCount s.idx)))

def queue (j : Plane.Stage) : Hy (List Scroll) :=
  germ (ShelfModel.Stage.bare j) fun s => scrolls s.head

def hCapacity : Hy ℕ :=
  germ ShelfModel.Stage.first fun s => s.head.budget

theorem capacity_large (n : ℕ) : hyPred₂ (· ≤ ·) (std n) hCapacity := by
  rw [← germ_const ShelfModel.Stage.first n, hCapacity, hyPred₂_iff]
  exact ShelfModel.plane (Plane.budget_ge fun _ => n)

theorem capacity_small (f : ℕ → ℕ) : hyPred₂ (· ≤ ·) (hyMap f hCapacity) hIdx := by
  rw [hCapacity, hyMap_germ, hIdx, hyPred₂_iff]
  exact ShelfModel.idx_ge f

theorem queue_short (j : Plane.Stage) :
    hyPred₂ (fun l c => l.length ≤ c) (queue j) hCapacity := by
  rw [queue, hCapacity, hyPred₂_germ_pair]
  filter_upwards [ShelfModel.plane PlaneExt.short] with w h
  simpa only [scrolls, List.length_map, ShelfModel.trim, Plane.trim, ShelfModel.Stage.bare] using
    (PlaneExt.trim_prefix j w.head).length_le.trans h

theorem queue_bound (j : Plane.Stage) :
    hyPred₂ (fun l h => ∀ b ∈ l, b.length ≤ h) (queue j) hHorizonN := by
  rw [queue, hHorizonN, hIdx, hyMap_germ, hyPred₂_germ_pair]
  exact Eventually.of_forall fun w b hb => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact List.length_take_le ..

theorem queue_mono {i j : Plane.Stage} (h : i ≤ j) :
    hyPred₂ (· <+: ·) (queue i) (queue j) := by
  rw [queue, queue, hyPred₂_germ_pair]
  filter_upwards [ShelfModel.plane (Plane.Stage.le_iff.mp h)] with w hw
  have ht : Plane.trim i w.head = Plane.trim i (Plane.trim j w.head) := (Plane.trim_trim hw).symm
  have hp : (Plane.trim i w.head).tape.flatten <+: (Plane.trim j w.head).tape.flatten := by
    rw [ht]; exact PlaneExt.trim_prefix i (Plane.trim j w.head)
  exact hp.map _

theorem queue_hits (x : Hy Letter) :
    ∃ j : Plane.Stage, hyPred₂ (fun a l => a ∈ l.flatten) x (queue j) := by
  obtain ⟨j, a, rfl⟩ := hy_single_germ x
  let ask (s : Plane.Sample) : Scroll :=
    (List.range (max s.idx (horizonCount s.idx))).map fun z => a ⟨s, z⟩
  refine ⟨PlaneExt.stageNext j.horizon, ?_⟩
  rw [queue, hyPred₂_germ_pair]
  filter_upwards [ShelfModel.plane (PlaneExt.capture j.horizon ask),
    stage_small j] with w hw hz
  refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hw, ?_⟩
  rw [List.take_of_length_le]
  · exact List.mem_map_of_mem (List.mem_range.mpr hz)
  · simp only [ask, List.length_map, List.length_range]; exact le_rfl

end PlaneExt

/-! ## 4. Verbatim `Oracle.Spec` (`EllipticRank/Oracle/Spec.lean`) -/

namespace Oracle

structure Ticket where
  code : ShelfModel.Alphabet 32

abbrev World := Finset Ticket
abbrev Reader := World → ℝ
abbrev Form := Reader →ₗ[ℝ] ℝ

structure Supports (σ : Form) (P : World → Prop) : Prop where
  const (x : ℝ) : σ (fun _ => x) = x
  positive (f : Reader) (B : ℝ)
    (hb : ∀ w, |f w| ≤ B)
    (hp : ∀ w, P w → 0 ≤ f w) : 0 ≤ σ f

theorem Supports.mono {σ : Form} {P Q : World → Prop}
    (h : Supports σ P) (h₀ : ∀ w, P w → Q w) : Supports σ Q :=
  ⟨h.1, fun f B hb hp => h.2 f B hb (fun w hw => hp w (h₀ w hw))⟩

def width : Hy ℝ := hexp (hexp ((17 / 16 : Hy ℝ) * hlog (hlog PlaneExt.hHorizonH)))

def precision : Hy ℝ :=
  let l := hlog (hlog PlaneExt.hHorizonH)
  max 2 (hexp (l / hlog (hlog l)))

def ceiling : Hy ℝ := hexp precision

abbrev Worlds := fixed World
abbrev Read := Arr Worlds HReal
abbrev Menu := IPred Read

def readAsReader (f : Read) : Hy Reader := by
  have hW : Worlds.token = GermKit.g ShelfModel.Stage.first (fun _ => World) := rfl
  have hR : HReal.token = GermKit.g ShelfModel.Stage.first (fun _ => ℝ) := rfl
  have hF : (Arr Worlds HReal).token = GermKit.g ShelfModel.Stage.first (fun _ => World → ℝ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  exact germ pf.choose.stage pf.choose_spec.choose

def rcard {α : Type} (s : Hy (Finset α)) : Hy ℝ :=
  hnatToReal (hyMap Finset.card s)

def Fits {α : Type} (s : Hy (Finset α)) : Prop :=
  Growth.Grow PlaneExt.hHorizonH (rcard s) 1

def Box (x : Hy ℝ) : Prop := 1 < precision - x ∧ precision - x < ceiling

def Wins (x y : Hy ℝ) : Prop :=
  precision - x ≤ (1 + 1 / precision ^ 2) * (precision - y)

/-- Verbatim `Oracle.Observer` (with `t ⊆ w` intact!). -/
structure Observer (full : Prop) where
  eval : Read → Hy ℝ
  realize (s : Hy (Finset Reader)) (t : Worlds) (hs : Fits s) (ht : Fits t) :
    ∃ σ : Hy Form,
      hyPred (fun f => Supports f (fun _ => True)) σ ∧
      (full → PlaneExt.hyPred₃
        (fun (f : Form) (b : ℝ) (u : World) => Supports f (fun w => (w.card : ℝ) ≤ b ∧ u ⊆ w))
        σ width t) ∧
      ∀ f : Read, hyPred₂ (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)
        (readAsReader f) s →
        eval f = hyMap₂ (fun (φ : Form) (r : Reader) => φ r) σ (readAsReader f)

theorem fits_empty {α : Type} : Fits (std (∅ : Finset α)) := by
  refine ⟨0, ?_⟩
  change |rcard (std (∅ : Finset α))| ≤ max 2 |PlaneExt.hHorizonH| ^ 0 * |1|
  rw [rcard, hyMap_std, Finset.card_empty]
  have h0 : hnatToReal (std 0) = 0 := by
    change hyMap (fun k : ℕ => (k : ℝ)) (std 0) = 0
    rw [hyMap_std]; rfl
  rw [h0, abs_zero, pow_zero, one_mul, abs_one]; exact zero_le_one

theorem fits_singleton {α : Type} (x : Hy α) : Fits (hyMap (fun a => ({a} : Finset α)) x) := by
  refine ⟨0, ?_⟩
  obtain ⟨j, a, rfl⟩ := hy_single_germ x
  change |hnatToReal (hyMap Finset.card (hyMap (fun a => ({a} : Finset α)) (germ j a)))| ≤
    max 2 |PlaneExt.hHorizonH| ^ 0 * |1|
  simp only [pow_zero, one_mul, abs_one]
  simp only [hnatToReal, hyMap_germ, Finset.card_singleton, Nat.cast_one]
  rw [germ_const j (1 : ℝ)]; change |(1 : Hy ℝ)| ≤ 1; simp

def Observer.around {full : Prop} (ω : Observer full) : Filter (Observer full) where
  sets := {p | ∃ s : Hy (Finset Reader), Fits s ∧
    ∀ t : Observer full,
      (∀ f : Read, hyPred₂ (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)
        (readAsReader f) s → t.eval f = ω.eval f) → t ∈ p}
  univ_sets := ⟨std ∅, fits_empty, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s, hs, h⟩ ss
    exact ⟨s, hs, fun t g => ss (h t g)⟩
  inter_sets := by
    rintro _ _ ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    have hfit : Fits (hyMap₂ (· ∪ ·) s s') := by
      obtain ⟨n, hn⟩ := hs
      obtain ⟨m, hm⟩ := hs'
      refine ⟨max n m + 1, ?_⟩
      change |rcard (hyMap₂ (· ∪ ·) s s')| ≤ max 2 |PlaneExt.hHorizonH| ^ (max n m + 1) * |1|
      change |rcard s| ≤ max 2 |PlaneExt.hHorizonH| ^ n * |1| at hn
      change |rcard s'| ≤ max 2 |PlaneExt.hHorizonH| ^ m * |1| at hm
      rw [abs_one, mul_one] at hn hm ⊢
      obtain ⟨j, a, b, ha, hb⟩ := hy_pair_germ s s'
      have hcard_le : rcard (hyMap₂ (· ∪ ·) s s') ≤ rcard s + rcard s' := by
        rw [← ha, ← hb]
        change hyPred₂ (· ≤ ·)
          (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (hyMap₂ (· ∪ ·) (germ j a) (germ j b))))
          (hyMap₂ (· + ·) (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (germ j a)))
            (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (germ j b))))
        simp only [hyMap_germ, hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
          exact_mod_cast Finset.card_union_le (a k) (b k))
      have hnn : 0 ≤ rcard (hyMap₂ (· ∪ ·) s s') := by
        rw [← ha, ← hb]
        change hyPred₂ (· ≤ ·) (std 0)
          (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (hyMap₂ (· ∪ ·) (germ j a) (germ j b))))
        rw [← germ_const j (0 : ℝ)]; simp only [hyMap_germ, hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      have hB1 : (1 : Hy ℝ) ≤ max 2 |PlaneExt.hHorizonH| := le_trans (by norm_num) (le_max_left _ _)
      have hB2 : (2 : Hy ℝ) ≤ max 2 |PlaneExt.hHorizonH| := le_max_left _ _
      rw [abs_of_nonneg hnn]
      calc rcard (hyMap₂ (· ∪ ·) s s')
          ≤ rcard s + rcard s' := hcard_le
        _ ≤ |rcard s| + |rcard s'| := by linarith [le_abs_self (rcard s), le_abs_self (rcard s')]
        _ ≤ max 2 |PlaneExt.hHorizonH| ^ max n m + max 2 |PlaneExt.hHorizonH| ^ max n m := by
              linarith [hn.trans (pow_le_pow_right₀ hB1 (le_max_left n m)),
                hm.trans (pow_le_pow_right₀ hB1 (le_max_right n m))]
        _ = 2 * max 2 |PlaneExt.hHorizonH| ^ max n m := by ring
        _ ≤ max 2 |PlaneExt.hHorizonH| * max 2 |PlaneExt.hHorizonH| ^ max n m :=
              mul_le_mul_of_nonneg_right hB2 (pow_nonneg (by linarith) _)
        _ = max 2 |PlaneExt.hHorizonH| ^ (max n m + 1) := by rw [pow_succ']
    refine ⟨hyMap₂ (· ∪ ·) s s', hfit, fun t g => ⟨h t ?_, h' t ?_⟩⟩
    · intro f hf
      apply g f
      obtain ⟨j, r0, a0, b0, hr, ha, hb⟩ := hy_triple_germ (readAsReader f) s s'
      rw [← hr, ← ha] at hf
      rw [← hr, ← ha, ← hb, hyMap₂_germ]
      exact (hyPred₂_iff _).mpr (((hyPred₂_iff _).mp hf).mono fun _ hk => Finset.mem_union_left _ hk)
    · intro f hf
      apply g f
      obtain ⟨j, r0, a0, b0, hr, ha, hb⟩ := hy_triple_germ (readAsReader f) s s'
      rw [← hr, ← hb] at hf
      rw [← hr, ← ha, ← hb, hyMap₂_germ]
      exact (hyPred₂_iff _).mpr (((hyPred₂_iff _).mp hf).mono fun _ hk => Finset.mem_union_right _ hk)

structure Spec {full : Prop} (ω : Observer full) : Prop where
  opt (s : Hy (Finset (Reader → Prop))) (hs : Fits s)
    (h : ∀ᶠ t in ω.around, ∀ m : Menu,
      hyPred₂ (fun (mp : Reader → Prop) (sf : Finset (Reader → Prop)) => mp ∈ sf)
        (by
          have hW : Worlds.token = GermKit.g ShelfModel.Stage.first (fun _ => World) := rfl
          have hR : HReal.token = GermKit.g ShelfModel.Stage.first (fun _ => ℝ) := rfl
          have hF : (Arr Worlds HReal).token = GermKit.g ShelfModel.Stage.first (fun _ => Reader) := by
            rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
          have hM : Menu.token = GermKit.g ShelfModel.Stage.first (fun _ => Reader → Prop) := by
            rw [Menu, IPred, Arr, obj₂, Obj.token_ofToken, hF]; rfl
          exact germ (GermKit.exists_pay ((tok_payload m).trans hM)).choose.stage
            (GermKit.exists_pay ((tok_payload m).trans hM)).choose_spec.choose) s →
      (∃ f, Truth (ieval m f)) ∧ ∀ f, Truth (ieval m f) → Box (t.eval f)) :
    ∃ p : Arr Menu Read, ∀ m : Menu,
      hyPred₂ (fun (mp : Reader → Prop) (sf : Finset (Reader → Prop)) => mp ∈ sf)
        (by
          have hW : Worlds.token = GermKit.g ShelfModel.Stage.first (fun _ => World) := rfl
          have hR : HReal.token = GermKit.g ShelfModel.Stage.first (fun _ => ℝ) := rfl
          have hF : (Arr Worlds HReal).token = GermKit.g ShelfModel.Stage.first (fun _ => Reader) := by
            rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
          have hM : Menu.token = GermKit.g ShelfModel.Stage.first (fun _ => Reader → Prop) := by
            rw [Menu, IPred, Arr, obj₂, Obj.token_ofToken, hF]; rfl
          exact germ (GermKit.exists_pay ((tok_payload m).trans hM)).choose.stage
            (GermKit.exists_pay ((tok_payload m).trans hM)).choose_spec.choose) s →
      Truth (ieval m (ieval p m)) ∧ ∀ f, Truth (ieval m f) → Wins (ω.eval (ieval p m)) (ω.eval f)

def Ready : Prop := ∃ ω : Observer True, Spec ω

end Oracle

/-! ## 5. `Particle.Tickets` (`EllipticRank/Particle/Tickets.lean`) -/

namespace Tickets

open Oracle

def bounded : Submodule ℝ Reader :=
  ⟨⟨⟨{f | ∃ b, ∀ w, |f w| ≤ b}, by
      rintro f g ⟨a, h⟩ ⟨b, k⟩
      exact ⟨a + b, fun w => (abs_add_le ..).trans (add_le_add (h w) (k w))⟩⟩,
    ⟨0, by simp⟩⟩,
    by
      rintro a f ⟨b, h⟩
      refine ⟨|a| * b, fun w => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)⟩

def clamp : Reader →ₗ[ℝ] Reader :=
  bounded.subtype.comp bounded.subtype.leftInverse

theorem clamp_bounded (f : Reader) : ∃ b, ∀ w, |clamp f w| ≤ b :=
  (bounded.subtype.leftInverse f).property

theorem clamp_eq (f : Reader) (h : f ∈ bounded) : clamp f = f :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj bounded.ker_subtype ⟨f, h⟩)

variable (p : ℝ)

def run (w : Oracle.World) : Point Reader := fun f => p - clamp f w

def desk : Desk Reader where
  domain := Set.Icc (fun f => p - (clamp_bounded f).choose) (fun f => p + (clamp_bounded f).choose)
  compact := isCompact_Icc
  convex := convex_Icc _ _

theorem mem_domain (w : Oracle.World) : run p w ∈ (desk p).domain := by
  constructor <;> intro f
  · exact sub_le_sub_left (le_of_abs_le ((clamp_bounded f).choose_spec w)) p
  · unfold run
    have := (clamp_bounded f).choose_spec w
    linarith [neg_abs_le (clamp f w)]

def filterCell (A : Set Oracle.World) : Cell Reader where
  zone := closedConvexHull ℝ (run p '' A)
  closed := isClosed_closedConvexHull
  convex := convex_closedConvexHull

variable {A : Set Oracle.World} {x : Point Reader}

private theorem rule (h : x ∈ (filterCell p A).zone)
    (f : Point Reader →ₗ[ℝ] ℝ) {b : ℝ} (cp : Continuous f)
    (hw : ∀ w ∈ A, f (run p w) = b) : f x = b := by
  have : run p '' A ⊆ f ⁻¹' ({b} : Set ℝ) := by
    rintro _ ⟨w, a, rfl⟩; exact hw w a
  exact closedConvexHull_min this ((convex_singleton _).linear_preimage f)
    (isClosed_singleton.preimage cp) h

private abbrev π (f : Reader) : Point Reader →ₗ[ℝ] ℝ := LinearMap.proj f

theorem realizes (h : x ∈ (filterCell p A).zone) :
    ∃ σ : Form, Supports σ (· ∈ A) ∧ ∀ f, σ f = p - x f := by
  have add (f g : Reader) : p - x (f + g) = (p - x f) + (p - x g) := by
    have : x (f + g) - (x f + x g) = -p :=
      rule p h (π (f + g) - (π f + π g))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _))) (by
          intro w _; simp [π, run]; ring)
    linarith
  have mul (c : ℝ) (f : Reader) : p - x (c • f) = c * (p - x f) := by
    have : x (c • f) - c * x f = p - c * p :=
      rule p h (π (c • f) - c • π f)
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _))) (by
          intro w _; simp [π, run]; ring)
    linarith
  refine ⟨⟨⟨fun f => p - x f, add⟩, mul⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro c
    let f : Reader := fun _ => c
    have : x f = p - c :=
      rule p h (π f) (continuous_apply _) (fun w _ =>
        congrArg (fun g : Reader => p - g w) (clamp_eq _ ⟨|c|, fun _ => le_rfl⟩))
    change p - x f = c; rw [this]; ring
  · intro f b hb hp
    have : run p '' A ⊆ π f ⁻¹' Set.Iic p := by
      rintro _ ⟨w, a, rfl⟩
      change p - clamp f w ≤ p
      rw [clamp_eq _ ⟨b, hb⟩]
      exact sub_le_self _ (hp w a)
    exact sub_nonneg.mpr (closedConvexHull_min this
      ((convex_Iic _).linear_preimage (π f)) (isClosed_Iic.preimage (continuous_apply _)) h)

variable (w0 : ℝ) (N : ℕ)

def holds (t : Oracle.World) := filterCell p {w | (w.card : ℝ) ≤ w0 ∧ t ⊆ w}

def base : Ledger Reader :=
  {c | ∃ t : Oracle.World, t.card ≤ N ∧ c = holds p w0 t}

theorem honored {L : Ledger Reader} (b : base p w0 N ⊆ L) (t : Oracle.World) (wt : t.card ≤ N) :
    (desk p).Ded L 1 (fun x =>
      ∃ σ : Form, Supports σ (fun w => (w.card : ℝ) ≤ w0 ∧ t ⊆ w) ∧
        ∀ f, σ f = p - x f) :=
  (Desk.ax (b ⟨t, wt, rfl⟩)).implies (fun _ h => realizes p h)

theorem feasible {n : ℕ} (h : (n : ℝ) * N ≤ w0) :
    (desk p).Viable (base p w0 N) n := by
  rintro ⟨s, sub, w, no⟩
  choose t wt ht using fun c : s => sub c.property
  let z := univ.biUnion t
  have wz : z.card ≤ n * N := by
    refine (card_biUnion_le_card_mul _ _ _ (fun c _ => wt c)).trans ?_
    rw [card_univ, Fintype.card_coe]
    gcongr
  refine no (run p z) ⟨mem_domain .., ?_⟩
  intro c hc
  rw [show c = holds p w0 (t ⟨c, hc⟩) from ht ⟨c, hc⟩]
  exact subset_closedConvexHull ⟨z, ⟨le_trans (by exact_mod_cast wz) h,
    subset_biUnion_of_mem _ (mem_univ _)⟩, rfl⟩

end Tickets

/-! ## 6. `Particle.Scroll` (`EllipticRank/Particle/Scroll.lean`) -/

namespace ScrollEnc

open ShelfModel Oracle Particle

abbrev Request := Query Oracle.Reader

private theorem fits_finset {n : ℕ} {X : Type} (h : Particle.Space n X) : Particle.Space n (Finset X) :=
  Particle.Space.inj Finset.val h.multiset Finset.val_injective

private theorem fits : Particle.Space 34 Request := by
  have t : Particle.Space 32 Ticket :=
    Particle.Space.inj Ticket.code le_rfl (by rintro ⟨_⟩ ⟨_⟩ h; congr)
  have i : Particle.Space 33 Oracle.Reader := (fits_finset t).arrow Particle.Space.real
  have ps : Particle.Space 34 (Oracle.Reader → Prop) :=
    Particle.Space.inj (fun p : Oracle.Reader → Prop => ({r | p r} : Set Oracle.Reader)) i.set
      (fun _ _ e => funext fun r => propext (Set.ext_iff.mp e r))
  exact ((fits_finset i).mono (by decide : 33 ≤ 34)).prod (fits_finset ps)

theorem exists_decode : ∃ f : Letter → Request, Function.Surjective f := by
  obtain ⟨g⟩ : Nonempty (Request ↪ Alphabet 34) := fits
  have inj : Function.Injective (fun q => (⟨34, g q⟩ : Letter)) :=
    fun _ _ e => g.injective (by simpa using e)
  exact ⟨_, (Function.leftInverse_invFun inj).surjective⟩

def decode : Letter → Request := exists_decode.choose

theorem decode_onto : Function.Surjective decode := exists_decode.choose_spec

def smallMail (n : ℕ) (l : Scroll) : Finset Request :=
  (l.map decode).toFinset.filter (·.Below n)

def bundle (n : ℕ) (l : Scroll) : Request :=
  ((smallMail n l).biUnion Prod.fst, (smallMail n l).biUnion Prod.snd)

theorem bundle_contains {n : ℕ} {l : Scroll} {a : Letter} (ha : a ∈ l) (h : (decode a).Below n) :
    decode a ≤ bundle n l := by
  have m : decode a ∈ smallMail n l :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ha), h⟩
  exact ⟨subset_biUnion_of_mem _ m, subset_biUnion_of_mem _ m⟩

theorem bundle_below {n : ℕ} {l : Scroll} (h : l.length ≤ n) :
    (bundle n l).Below (n * n) := by
  have w : (smallMail n l).card ≤ n :=
    (card_filter_le ..).trans ((List.toFinset_card_le ..).trans (by simpa))
  have m : ∀ q ∈ smallMail n l, q.Below n := fun _ hq => (mem_filter.mp hq).2
  exact ⟨(card_biUnion_le_card_mul _ _ _ (fun q hq => (m q hq).1)).trans
    (Nat.mul_le_mul_right _ w),
    (card_biUnion_le_card_mul _ _ _ (fun q hq => (m q hq).2)).trans
    (Nat.mul_le_mul_right _ w)⟩

end ScrollEnc

end Conjectures.Bsd.OraclePlateProof

end O06aOracleSpec
-- ===== end Conjectures.Bsd.OraclePlateProof.O06aOracleSpec =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.O06bOracleBridge =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete unconditional proof of verbatim `NSA.Oracle.Ready`
(`∃ ω : Oracle.Observer True, Oracle.Spec ω`) anchored directly onto
`Conjectures.Bsd.ShaAvArenaV2.{NSA,ShelfModel}` and `O01..O06a`.

Zero custom tactics, pure std axioms, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Particle/Params.lean
- OAI/NumberTheory/EllipticRank/Particle/Trail.lean
- OAI/NumberTheory/EllipticRank/Particle/Observe.lean
- OAI/NumberTheory/EllipticRank/Particle/Ready.lean
-/

noncomputable section O06bOracleBridge

namespace Conjectures.Bsd.OraclePlateProof.Run

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Particle
open Conjectures.Bsd.OraclePlateProof.PlaneExt
open Conjectures.Bsd.OraclePlateProof.Oracle
open scoped Classical

/-! ## 1. Internal `Arr` / `Hy` round-trip bridge -/

private theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G GermKit.D.{0})
    (h : GermKit.tok d = I.token) : payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

private theorem stage_first_le (j : ShelfModel.Stage) : ShelfModel.Stage.first ≤ j :=
  ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
    Filter.Eventually.of_forall fun w => by
      change ShelfModel.Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
        ShelfModel.Sample.mk (Plane.trim Plane.Stage.first w.head) 0
      rw [Plane.trim_trim (Nat.zero_le _)]⟩

private theorem pay_grow {j k : ShelfModel.Stage} (h : j ≤ k) {α : Type}
    (x : ShelfModel.Sample → α) :
    GermKit.pay k (fun i => x ((Reidx.grow h).run i)) = GermKit.pay j x :=
  GermKit.pay_reidx (Reidx.grow h) x

private theorem g_grow.{u} {j k : ShelfModel.Stage} (h : j ≤ k) {α : Type u}
    (x : ShelfModel.Sample → α) :
    GermKit.g k (fun i => x ((Reidx.grow h).run i)) = GermKit.g j x :=
  GermKit.g_reidx (Reidx.grow h) x

theorem grow_eqv {j k : ShelfModel.Stage} (h : j ≤ k) :
    ∀ᶠ w in ShelfModel.full, (Reidx.grow h).run (ShelfModel.trim k w) = ShelfModel.trim j w :=
  (Reidx.grow h).eqv

def planeJoint (i j : Plane.Stage) : Plane.Stage := fun n => max (i.at n) (j.at n)

theorem le_planeJoint_left (i j : Plane.Stage) : i ≤ planeJoint i j :=
  Filter.Eventually.of_forall fun _ => le_max_left ..

theorem le_planeJoint_right (i j : Plane.Stage) : j ≤ planeJoint i j :=
  Filter.Eventually.of_forall fun _ => le_max_right ..

private theorem hy_2_eq : (2 : Hy ℝ) = std (2 : ℝ) := by
  show (std (2 : ℝ)) = std (2 : ℝ); rfl

private theorem hy_17_16_eq : (17 / 16 : Hy ℝ) = std (17 / 16 : ℝ) := by
  change hyMap₂ (· / ·) (std ((17 : ℕ) : ℝ)) (std ((16 : ℕ) : ℝ)) = std (17 / 16 : ℝ)
  rw [hyMap₂_std]; norm_num

private theorem gc_eq_g_const (j : ShelfModel.Stage) (α : Type) :
    GermKit.gc Type α = GermKit.g j (fun _ => α) :=
  (g_grow (stage_first_le j) (fun _ => α)).symm

private theorem tok_arr_const {A B : Obj.{0}} {α β : Type}
    (hA : A.token = GermKit.g ShelfModel.Stage.first (fun _ => α))
    (hB : B.token = GermKit.g ShelfModel.Stage.first (fun _ => β)) :
    (Arr A B).token = GermKit.g ShelfModel.Stage.first (fun _ => α → β) := by
  rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl

private theorem tok_hreal : HReal.token = GermKit.g ShelfModel.Stage.first (fun _ => ℝ) := rfl
private theorem tok_hprop : (fixed Prop).token = GermKit.g ShelfModel.Stage.first (fun _ => Prop) := rfl
private theorem tok_worlds : Worlds.token = GermKit.g ShelfModel.Stage.first (fun _ => Oracle.World) := rfl
theorem tok_read : Read.token = GermKit.g ShelfModel.Stage.first (fun _ => Oracle.Reader) :=
  tok_arr_const tok_worlds tok_hreal
theorem tok_menu : Menu.token = GermKit.g ShelfModel.Stage.first (fun _ => Oracle.Reader → Prop) :=
  tok_arr_const tok_read tok_hprop
private theorem tok_vector : (Arr Read HReal).token = GermKit.g ShelfModel.Stage.first (fun _ => Oracle.Reader → ℝ) :=
  tok_arr_const tok_read tok_hreal
private theorem tok_event : (IPred (Arr Read HReal)).token =
    GermKit.g ShelfModel.Stage.first (fun _ => (Oracle.Reader → ℝ) → Prop) :=
  tok_arr_const tok_vector tok_hprop
theorem tok_pick : (Arr Menu Read).token =
    GermKit.g ShelfModel.Stage.first (fun _ => (Oracle.Reader → Prop) → Oracle.Reader) :=
  tok_arr_const tok_menu tok_read

private theorem germ_of_pay_eq_const {α : Type} {j k : ShelfModel.Stage}
    {x y : ShelfModel.Sample → α}
    (h : GermKit.pay j x = GermKit.pay k y) :
    germ j x = germ k y := by
  let m := j.joint k
  have hj : j ≤ m := ShelfModel.Stage.le_joint_left j k
  have hk : k ≤ m := ShelfModel.Stage.le_joint_right j k
  let rj := Reidx.grow hj
  let rk := Reidx.grow hk
  have h' : GermKit.pay m (fun i => x (rj i)) = GermKit.pay m (fun i => y (rk i)) := by
    rw [pay_grow hj x, pay_grow hk y]; exact h
  have hev : ∀ᶠ i in base m, x (rj i) = y (rk i) := GermKit.pay_eq.mp h'
  rw [germ_reidx j m hj x, germ_reidx k m hk y]
  exact germ_eq.mpr hev

def dropConst {I : Obj.{0}} {α : Type}
    (hI : I.token = GermKit.g ShelfModel.Stage.first (fun _ => α)) (x : I) : Hy α :=
  let pf := GermKit.exists_pay ((tok_payload x).trans hI)
  germ pf.choose.stage pf.choose_spec.choose

def liftConst {I : Obj.{0}} {α : Type}
    (hI : I.token = GermKit.g ShelfModel.Stage.first (fun _ => α)) (x : Hy α) : I :=
  let s := hy_single_germ x
  let j := s.choose
  let f := s.choose_spec.choose
  fromPayload I (GermKit.pay j f)
    ((GermKit.tok_pay j f).trans ((gc_eq_g_const j α).symm.trans hI.symm))

private theorem dropConst_eq_of_pay {I : Obj.{0}} {α : Type}
    (hI : I.token = GermKit.g ShelfModel.Stage.first (fun _ => α))
    (x : I) {j : ShelfModel.Stage} {f : ShelfModel.Sample → α}
    (h : payload x = GermKit.pay j f) : dropConst hI x = germ j f := by
  unfold dropConst
  exact germ_of_pay_eq_const ((GermKit.exists_pay ((tok_payload x).trans hI)).choose_spec.choose_spec.trans h)

theorem dropConst_liftConst {I : Obj.{0}} {α : Type}
    (hI : I.token = GermKit.g ShelfModel.Stage.first (fun _ => α)) (x : Hy α) :
    dropConst hI (liftConst hI x) = x := by
  unfold liftConst
  have hspec := (hy_single_germ x).choose_spec.choose_spec
  rw [dropConst_eq_of_pay hI _ (payload_fromPayload _ _)]
  exact hspec

private theorem dropConst_hreal (x : Hy ℝ) : dropConst tok_hreal x = x := by
  obtain ⟨j, f, rfl⟩ := hy_single_germ x
  apply dropConst_eq_of_pay
  have he : germEquiv ℝ (germ j f) = GermKit.g j f := (germEquiv ℝ).apply_symm_apply _
  change (GermKit.payCEquiv ℝ (germEquiv ℝ (germ j f))).1 = GermKit.pay j f
  rw [he]; rfl

private theorem dropConst_hprop (x : Hy Prop) : dropConst tok_hprop x = x := by
  obtain ⟨j, f, rfl⟩ := hy_single_germ x
  apply dropConst_eq_of_pay
  have he : germEquiv Prop (germ j f) = GermKit.g j f := (germEquiv Prop).apply_symm_apply _
  change (GermKit.payCEquiv Prop (germEquiv Prop (germ j f))).1 = GermKit.pay j f
  rw [he]; rfl

private theorem dmk_apply_eq {α₁ β₁ α₂ β₂ : Type}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {x₁ : α₁} {x₂ : α₂}
    (hβ : β₁ = β₂)
    (hf : (⟨α₁ → β₁, f₁⟩ : GermKit.D.{0}) = ⟨α₂ → β₂, f₂⟩)
    (hx : (⟨α₁, x₁⟩ : GermKit.D.{0}) = ⟨α₂, x₂⟩) :
    (⟨β₁, f₁ x₁⟩ : GermKit.D.{0}) = ⟨β₂, f₂ x₂⟩ := by
  subst hβ
  have hα : α₁ = α₂ := (GermKit.D.mk.inj hx).1
  subst hα
  have hfe : f₁ = f₂ := eq_of_heq (GermKit.D.mk.inj hf).2
  have hxe : x₁ = x₂ := eq_of_heq (GermKit.D.mk.inj hx).2
  subst hfe; subst hxe; rfl

private theorem payload_ieval_const {A B : Obj.{0}} {α β : Type}
    (hA : A.token = GermKit.g ShelfModel.Stage.first (fun _ => α))
    (hB : B.token = GermKit.g ShelfModel.Stage.first (fun _ => β))
    (f : Arr A B) (x : A) :
    dropConst hB (ieval f x) =
      hyMap₂ (fun g a => g a) (dropConst (tok_arr_const hA hB) f) (dropConst hA x) := by
  have hpay_eval : ∃ (k : ShelfModel.Stage) (fv : ShelfModel.Sample → (α → β))
      (xv : ShelfModel.Sample → α),
      payload f = GermKit.pay k fv ∧ payload x = GermKit.pay k xv ∧
      payload (ieval f x) = GermKit.pay k (fun i => fv i (xv i)) := by
    unfold ieval
    set pt := obj_pair_tok A B
    let j0 := pt.choose
    let α0 := pt.choose_spec.choose
    let β0 := pt.choose_spec.choose_spec.choose
    have hA0 : A.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec.choose_spec.1
    have hB0 : B.token = GermKit.g j0 β0 := pt.choose_spec.choose_spec.choose_spec.2
    have hF0 : (Arr A B).token = GermKit.g j0 (fun i => α0 i → β0 i) := by
      rw [Arr, obj₂, Obj.token_ofToken, hA0, hB0]; rfl
    set pf := GermKit.exists_pay ((tok_payload f).trans hF0)
    set px := GermKit.exists_pay ((tok_payload x).trans (hA0.trans (GermKit.g_reidx pf.choose α0).symm))
    let rf := pf.choose
    let fv0 := pf.choose_spec.choose
    let rx := px.choose
    let xv0 := px.choose_spec.choose
    set pf' := GermKit.exists_pay ((tok_payload f).trans (tok_arr_const hA hB))
    set px' := GermKit.exists_pay ((tok_payload x).trans hA)
    let k := rx.stage.joint (pf'.choose.stage.joint px'.choose.stage)
    have hkr : rx.stage ≤ k := ShelfModel.Stage.le_joint_left ..
    have hkf : pf'.choose.stage ≤ k :=
      (ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..)
    have hkx : px'.choose.stage ≤ k :=
      (ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)
    let rr := Reidx.grow hkr
    let rf' := Reidx.grow hkf
    let rx' := Reidx.grow hkx
    let fv : ShelfModel.Sample → (α → β) := fun i => pf'.choose_spec.choose (rf' i)
    let xv : ShelfModel.Sample → α := fun i => px'.choose_spec.choose (rx' i)
    have hpf : payload f = GermKit.pay k fv :=
      pf'.choose_spec.choose_spec.symm.trans (GermKit.pay_reidx rf' _).symm
    have hpx : payload x = GermKit.pay k xv :=
      px'.choose_spec.choose_spec.symm.trans (GermKit.pay_reidx rx' _).symm
    have hβ_eq : ∀ᶠ i in base k, β0 (rf (rx (rr i))) = β := by
      have g1 : GermKit.g k (fun i => β0 (rf (rx (rr i)))) = GermKit.g k (fun _ => β) := by
        have hstep : GermKit.g k (fun i => β0 (rf (rx (rr i)))) = GermKit.g rx.stage (fun i => β0 (rf (rx i))) :=
          g_grow hkr (fun i => β0 (rf (rx i)))
        rw [hstep, GermKit.g_reidx rx (fun i => β0 (rf i)),
          GermKit.g_reidx rf β0, ← hB0, hB]
        exact g_grow (stage_first_le k) (fun _ => β)
      exact GermKit.geq.mp g1
    refine ⟨k, fv, xv, hpf, hpx, ?_⟩
    rw [payload_fromPayload]
    have hpay_lhs : GermKit.pay rx.stage (fun i => fv0 (rx i) (xv0 i)) =
        GermKit.pay k (fun i => fv0 (rx (rr i)) (xv0 (rr i))) :=
      (GermKit.pay_reidx rr (fun i => fv0 (rx i) (xv0 i))).symm
    rw [hpay_lhs]
    apply GermKit.geq.mpr
    have heF : ∀ᶠ i in base k,
        (⟨α0 (rf (rx (rr i))) → β0 (rf (rx (rr i))), fv0 (rx (rr i))⟩ : GermKit.D.{0}) =
        ⟨α → β, fv i⟩ := by
      have : GermKit.pay k (fun i => fv0 (rx (rr i))) = GermKit.pay k fv := by
        have hs : GermKit.pay k (fun i => fv0 (rx (rr i))) = GermKit.pay rx.stage (fun i => fv0 (rx i)) :=
          GermKit.pay_reidx rr (fun i => fv0 (rx i))
        rw [hs, GermKit.pay_reidx rx fv0, pf.choose_spec.choose_spec, hpf]
      exact GermKit.geq.mp this
    have heX : ∀ᶠ i in base k,
        (⟨α0 (rf (rx (rr i))), xv0 (rr i)⟩ : GermKit.D.{0}) =
        ⟨α, xv i⟩ := by
      have : GermKit.pay k (fun i => xv0 (rr i)) = GermKit.pay k xv := by
        have hs : GermKit.pay k (fun i => xv0 (rr i)) = GermKit.pay rx.stage xv0 :=
          GermKit.pay_reidx rr xv0
        rw [hs, px.choose_spec.choose_spec, hpx]
      exact GermKit.geq.mp this
    filter_upwards [hβ_eq, heF, heX] with i hb hf hx
    exact dmk_apply_eq hb hf hx
  obtain ⟨k, fv, xv, hf, hx, he⟩ := hpay_eval
  rw [dropConst_eq_of_pay hB _ he, dropConst_eq_of_pay (tok_arr_const hA hB) f hf,
    dropConst_eq_of_pay hA x hx, hyMap₂_germ]

theorem readAsReader_eq_drop (f : Read) : readAsReader f = dropConst tok_read f := rfl

theorem Truth_ieval_menu (m : Menu) (f : Read) :
    Truth (ieval m f) ↔
      hyPred₂ (fun (mp : Oracle.Reader → Prop) (r : Oracle.Reader) => mp r)
        (dropConst tok_menu m) (readAsReader f) := by
  have := payload_ieval_const tok_read tok_hprop m f
  rw [dropConst_hprop] at this
  rw [this]; rfl

private theorem eval_vector_eq (v : Arr Read HReal) (f : Read) :
    ieval v f = hyMap₂ (fun g r => g r) (dropConst tok_vector v) (readAsReader f) := by
  have := payload_ieval_const tok_read tok_hreal v f
  rw [dropConst_hreal] at this
  exact this

private theorem Truth_ieval_event (P : IPred (Arr Read HReal)) (v : Arr Read HReal) :
    Truth (ieval P v) ↔
      hyPred₂ (fun (E : (Oracle.Reader → ℝ) → Prop) (x : Oracle.Reader → ℝ) => E x)
        (dropConst tok_event P) (dropConst tok_vector v) := by
  have := payload_ieval_const tok_vector tok_hprop P v
  rw [dropConst_hprop] at this
  rw [this]; rfl

theorem readAsReader_ieval_pick (p : Arr Menu Read) (m : Menu) :
    readAsReader (ieval p m) =
      hyMap₂ (fun g mp => g mp) (dropConst tok_pick p) (dropConst tok_menu m) :=
  payload_ieval_const tok_menu tok_read p m

/-! ## 2. Extra `hyPred` / joint-stage helpers -/

def hyPred₄ {α β γ δ : Type} (p : α → β → γ → δ → Prop)
    (a : Hy α) (b : Hy β) (c : Hy γ) (d : Hy δ) : Prop :=
  Truth (hyMap₂ (fun f z => f z) (hyMap₃ p a b c) d)

theorem hyPred₄_iff {α β γ δ : Type} (p : α → β → γ → δ → Prop) {j : ShelfModel.Stage}
    {a : ShelfModel.Sample → α} {b : ShelfModel.Sample → β}
    {c : ShelfModel.Sample → γ} {d : ShelfModel.Sample → δ} :
    hyPred₄ p (germ j a) (germ j b) (germ j c) (germ j d) ↔
      ∀ᶠ s in base j, p (a s) (b s) (c s) (d s) := by
  rw [hyPred₄, Truth, hyMap₃_germ, hyMap₂_germ, germ, Equiv.apply_symm_apply]
  change (↑((fun s => p (a s) (b s) (c s) (d s)) ∘ ShelfModel.trim j) : Germ ShelfModel.full Prop) =
    ↑((fun _ => True) ∘ ShelfModel.trim ShelfModel.Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in ShelfModel.full, p (a (ShelfModel.trim j w)) (b (ShelfModel.trim j w)) (c (ShelfModel.trim j w)) (d (ShelfModel.trim j w)) = True) ↔
    ∀ᶠ w in ShelfModel.full, p (a (ShelfModel.trim j w)) (b (ShelfModel.trim j w)) (c (ShelfModel.trim j w)) (d (ShelfModel.trim j w))
  simp only [eq_iff_iff, iff_true]

theorem hy_exists_repr {α : Type} (a : Hy α) (j : ShelfModel.Stage)
    (h : GermKit.support (germEquiv α a) ≤ j) :
    ∃ x : ShelfModel.Sample → α, germ j x = a := by
  obtain ⟨x, hx⟩ := GermKit.support_le h
  exact ⟨x, (germEquiv α).symm_apply_eq.mpr hx⟩

/-! ## 3. Exact `Params` (`EllipticRank/Particle/Params.lean`) -/

def hSize : Hy ℕ := hyMap₂ (· ^ ·) hHorizonN hCapacity

def hDial : Hy Clock := hyMap₂ schedule precision hSize

theorem capacity_gt_zero : hyPred (fun k => 1 ≤ k) hCapacity := by
  have := capacity_large 1
  rw [← germ_const ShelfModel.Stage.first 1, hCapacity, hyPred₂_iff] at this
  exact (hyPred_iff _).mpr this

theorem horizonN_ge_idx : hyPred₂ (· ≤ ·) hIdx hHorizonN := by
  rw [hHorizonN, hIdx, hyMap_germ, hyPred₂_iff]
  exact Eventually.of_forall fun _ => le_max_left ..

theorem horizonN_gt_one : hyPred (fun n => 1 < n) hHorizonN := by
  have h2 := capacity_large 2
  have hi := capacity_small id
  rw [← germ_const ShelfModel.Stage.first 2, hCapacity, hyPred₂_iff] at h2
  rw [hCapacity, hyMap_germ, hIdx, hyPred₂_iff] at hi
  rw [hHorizonN, hIdx, hyMap_germ, hyPred_iff]
  filter_upwards [h2, hi] with w hw1 hw2
  have : 2 ≤ w.head.idx := hw1.trans hw2
  exact lt_of_lt_of_le (by omega : 1 < 2) (this.trans (le_max_left ..))

theorem size_bound {α : Type} {s : Hy (Finset α)} (h : Fits s) :
    hyPred₂ (fun sf n => sf.card ≤ n) s hSize := by
  obtain ⟨k, hk⟩ := h
  change |rcard s| ≤ max 2 |hHorizonH| ^ k * |1| at hk
  rw [abs_one, mul_one] at hk
  have hcap : hyPred₂ (· ≤ ·) (std k) hCapacity := capacity_large k
  have hn1 : hyPred (fun n => 1 < n) hHorizonN := horizonN_gt_one
  obtain ⟨j, sj, nj, kj, hsj, hnj, hkj⟩ := hy_triple_germ s hHorizonN hCapacity
  have hks : hyPred₂ (· ≤ ·) (germ j fun _ => k) (germ j kj) := by
    rw [germ_const j k, hkj]; exact hcap
  have h2le : hyPred (fun n => 2 ≤ n) (germ j nj) := by
    rw [hnj]; exact hyPred_mono hn1 fun _ h => h
  have hkle := (hyPred₂_iff (· ≤ ·)).mp hks
  have h2ev := (hyPred_iff (fun n => 2 ≤ n)).mp h2le
  have hk_j : hyPred₂ (fun (sf : Finset α) (n : ℕ) => (sf.card : ℝ) ≤ (n : ℝ) ^ k) (germ j sj) (germ j nj) := by
    rw [hsj, hnj]
    have hmax : max 2 |hHorizonH| = hHorizonH := by
      have : hyPred (fun n : ℕ => (2 : ℝ) ≤ (n : ℝ)) hHorizonN :=
        hyPred_mono hn1 fun n hn => by exact_mod_cast hn
      have hpos : (2 : Hy ℝ) ≤ hHorizonH := by
        rw [hHorizonH, hnatToReal, hy_2_eq, ← germ_const ShelfModel.Stage.first (2 : ℝ)]
        obtain ⟨j0, n0, hn0⟩ := hy_single_germ hHorizonN
        rw [← hn0, hyMap_germ]
        rw [← hn0] at this
        change hyPred₂ (· ≤ ·) (germ j0 fun _ => (2 : ℝ)) (germ j0 fun s => (n0 s : ℝ))
        rw [hyPred₂_iff]
        exact (hyPred_iff (fun n : ℕ => (2 : ℝ) ≤ (n : ℝ))).mp this
      rw [abs_of_nonneg (by linarith), max_eq_right hpos]
    rw [hmax] at hk
    have hle : rcard s ≤ hHorizonH ^ k := (le_abs_self _).trans hk
    obtain ⟨j1, a1, n1, ha1, hn1'⟩ := hy_pair_germ s hHorizonN
    have hH1 : hHorizonH = hnatToReal (germ j1 n1) := by rw [hHorizonH, ← hn1']
    rw [← ha1, hH1] at hle
    rw [← ha1, ← hn1']
    have : hyPred₂ (· ≤ ·) (hnatToReal (hyMap Finset.card (germ j1 a1)))
        ((hnatToReal (germ j1 n1)) ^ k) := hle
    rw [hnatToReal, hnatToReal, hyMap_germ, hyMap_germ] at this
    have hpow : ∀ m : ℕ, (germ j1 fun s => (n1 s : ℝ)) ^ m = germ j1 fun s => (n1 s : ℝ) ^ m := by
      intro m; induction m with
      | zero =>
        rw [pow_zero]
        change (1 : Hy ℝ) = germ j1 fun _ => (1 : ℝ)
        exact (germ_const j1 (1 : ℝ)).symm
      | succ m ih =>
        rw [pow_succ, ih]
        change hyMap₂ (· * ·) (germ j1 fun s => (n1 s : ℝ) ^ m) (germ j1 fun s => (n1 s : ℝ)) = _
        rw [hyMap₂_germ]
        exact congrArg (germ j1) (funext fun s => (pow_succ (n1 s : ℝ) m).symm)
    rw [hyMap_germ, hpow k, hyPred₂_iff] at this
    exact (hyPred₂_iff _).mpr this
  rw [hSize, ← hsj, ← hnj, ← hkj, hyMap₂_germ, hyPred₂_iff]
  filter_upwards [(hyPred₂_iff _).mp hk_j, hkle, h2ev] with w hw1 hw2 hw3
  have hw1' : (sj w).card ≤ (nj w) ^ k := by exact_mod_cast hw1
  exact hw1'.trans (Nat.pow_le_pow_right (by omega) hw2)

theorem horizon_le_size : hyPred₂ (· ≤ ·) hHorizonN hSize := by
  have hk := (hyPred_iff _).mp capacity_gt_zero
  rw [hSize, hHorizonN, hIdx, hCapacity, hyMap_germ, hyMap₂_germ, hyPred₂_iff]
  filter_upwards [hk] with w hw
  exact Nat.le_self_pow (by omega) _

theorem window_ok :
    hyPred (fun c => c.OK) hDial ∧
    hyPred₄ (fun (c : Clock) (k n : ℕ) (w : ℝ) => (c.span (k + k) : ℝ) * (n : ℝ) ≤ w)
      hDial hCapacity hSize width := by
  have hg := (hyPred_iff _).mp capacity_gt_zero
  let capFn : ℕ → ℕ := fun k => ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000 * (k : ℝ)))))⌉₊
  have he1 : ∀ᶠ w in base ShelfModel.Stage.first, capFn w.head.budget ≤ w.head.idx := by
    have := capacity_small capFn
    rw [hCapacity, hyMap_germ, hIdx, hyPred₂_iff] at this
    exact this
  have hdef : ∀ᶠ w in base ShelfModel.Stage.first,
      let H := max w.head.idx (horizonCount w.head.idx)
      let l := Real.log (Real.log (H : ℝ))
      let u := Real.log (Real.log l)
      let p := max 2 (Real.exp (l / u))
      let k := w.head.budget
      let n := H ^ k
      (schedule p n).OK ∧ ((schedule p n).span (k + k) : ℝ) * (n : ℝ) ≤ Real.exp (Real.exp (17 / 16 * l)) := by
    filter_upwards [hg, he1] with w hk he
    exact Particle.scheduled hk (max w.head.idx (horizonCount w.head.idx)) (he.trans (le_max_left ..))
  have hH_eq : hHorizonH = germ ShelfModel.Stage.first (fun w => ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ)) := by
    simp only [hHorizonH, hnatToReal, hHorizonN, hIdx, hyMap_germ]
  have hSize_eq : hSize = germ ShelfModel.Stage.first (fun w =>
      (max w.head.idx (horizonCount w.head.idx)) ^ w.head.budget) := by
    simp only [hSize, hHorizonN, hIdx, hCapacity, hyMap_germ, hyMap₂_germ]
  have hP_eq : precision = germ ShelfModel.Stage.first (fun w =>
      let l := Real.log (Real.log ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ))
      max 2 (Real.exp (l / Real.log (Real.log l)))) := by
    unfold precision
    rw [hH_eq]
    simp only [hlog, hexp, hyMap_germ]
    rw [show (germ ShelfModel.Stage.first fun i => Real.log (Real.log ((max i.head.idx (horizonCount i.head.idx) : ℕ) : ℝ))) /
          (germ ShelfModel.Stage.first fun i => Real.log (Real.log (Real.log (Real.log ((max i.head.idx (horizonCount i.head.idx) : ℕ) : ℝ))))) =
          hyMap₂ (· / ·) (germ ShelfModel.Stage.first _) (germ ShelfModel.Stage.first _) from rfl,
        hyMap₂_germ, hyMap_germ, hy_2_eq, ← germ_const ShelfModel.Stage.first (2 : ℝ)]
    change hyMap₂ max (germ ShelfModel.Stage.first _) (germ ShelfModel.Stage.first _) = _
    rw [hyMap₂_germ]
  have hDial_eq : hDial = germ ShelfModel.Stage.first (fun w =>
      let H := max w.head.idx (horizonCount w.head.idx)
      let l := Real.log (Real.log (H : ℝ))
      schedule (max 2 (Real.exp (l / Real.log (Real.log l)))) (H ^ w.head.budget)) := by
    rw [hDial, hP_eq, hSize_eq, hyMap₂_germ]
  have hWidth_eq : width = germ ShelfModel.Stage.first (fun w =>
      Real.exp (Real.exp (17 / 16 * Real.log (Real.log ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ))))) := by
    unfold width
    rw [hH_eq, hy_17_16_eq, ← germ_const ShelfModel.Stage.first (17 / 16 : ℝ)]
    simp only [hlog, hexp, hyMap_germ]
    change hyMap Real.exp (hyMap Real.exp (hyMap₂ (· * ·) (germ ShelfModel.Stage.first _) (germ ShelfModel.Stage.first _))) = _
    simp only [hyMap₂_germ, hyMap_germ]
  constructor
  · rw [hDial_eq, hyPred_iff]; exact hdef.mono fun _ h => h.1
  · let fc : ShelfModel.Sample → Clock := fun w =>
      let H := max w.head.idx (horizonCount w.head.idx)
      let l := Real.log (Real.log (H : ℝ))
      schedule (max 2 (Real.exp (l / Real.log (Real.log l)))) (H ^ w.head.budget)
    let fk : ShelfModel.Sample → ℕ := fun w => w.head.budget
    let fn : ShelfModel.Sample → ℕ := fun w => max w.head.idx (horizonCount w.head.idx) ^ w.head.budget
    let fw : ShelfModel.Sample → ℝ := fun w =>
      Real.exp (Real.exp (17 / 16 * Real.log (Real.log ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ))))
    have hD' : hDial = germ ShelfModel.Stage.first fc := hDial_eq
    have hK' : hCapacity = germ ShelfModel.Stage.first fk := rfl
    have hN' : hSize = germ ShelfModel.Stage.first fn := hSize_eq
    have hW' : width = germ ShelfModel.Stage.first fw := hWidth_eq
    rw [hD', hK', hN', hW']
    exact (hyPred₄_iff (fun (c : Clock) (k n : ℕ) (w : ℝ) => (c.span (k + k) : ℝ) * (n : ℝ) ≤ w)).mpr
      (hdef.mono fun _ h => h.2)

/-! ## 4. `Trail` (`EllipticRank/Particle/Trail.lean`) -/

abbrev Book := Hy (Ledger Oracle.Reader)

def incl (A B : Book) : Prop := hyPred₂ (· ⊆ ·) A B

def origin : Book := hyMap₃ Tickets.base precision width hSize

def desk : Hy (Desk Oracle.Reader) := hyMap Tickets.desk precision

def viable (A : Book) (n : Hy ℕ) : Prop :=
  hyPred₃ (fun (D : Desk Oracle.Reader) (L : Ledger Oracle.Reader) (k : ℕ) => D.Viable L k) desk A n

def cost (n : Hy ℕ) : Hy ℕ := hyMap₂ Clock.span hDial n

def response (A : Book) (k : Hy ℕ) (q : Hy ScrollEnc.Request) : Prop :=
  Truth (hyMap₂ (fun f z => f z)
    (hyMap₃ (fun (D : Desk Oracle.Reader) (c : Clock) (ZL : Ledger Oracle.Reader × Ledger Oracle.Reader)
      (kp : ℕ × ScrollEnc.Request) => D.Response c ZL.1 ZL.2 kp.1 kp.2)
      desk hDial (hyMap₂ Prod.mk origin A))
    (hyMap₂ Prod.mk k q))

structure Trail (reserve : Hy ℕ) where
  stage : Plane.Stage → Book
  mono {i j : Plane.Stage} (h : i ≤ j) : incl (stage i) (stage j)
  low (j : Plane.Stage) : incl origin (stage j)
  live (j : Plane.Stage) : viable (stage j) (std 3)
  hit (q : Hy ScrollEnc.Request) (small : hyPred₂ Particle.Query.Below q hSize) :
    ∃ j : Plane.Stage, response (stage j) reserve q

private def messages (l : Hy (List Scroll)) : Hy (List ScrollEnc.Request) :=
  hyMap₂ (fun n ls => ls.map (ScrollEnc.bundle n)) hSize l

theorem response_iff_germ {j : ShelfModel.Stage}
    {D0 : ShelfModel.Sample → Desk Oracle.Reader}
    {c0 : ShelfModel.Sample → Clock}
    {Z0 A0 : ShelfModel.Sample → Ledger Oracle.Reader}
    {k0 : ShelfModel.Sample → ℕ}
    {q0 : ShelfModel.Sample → ScrollEnc.Request}
    (hD : germ j D0 = desk) (hc : germ j c0 = hDial) (hZ : germ j Z0 = origin) :
    response (germ j A0) (germ j k0) (germ j q0) ↔
      ∀ᶠ s in base j, (D0 s).Response (c0 s) (Z0 s) (A0 s) (k0 s) (q0 s) := by
  unfold response Truth
  rw [← hD, ← hc, ← hZ]
  rw [hyMap₂_germ Prod.mk j Z0 A0]
  rw [hyMap₃_germ]
  rw [hyMap₂_germ Prod.mk j k0 q0]
  rw [hyMap₂_germ]
  rw [germ, Equiv.apply_symm_apply]
  change ((↑((fun s => (D0 s).Response (c0 s) (Z0 s) (A0 s) (k0 s) (q0 s)) ∘ ShelfModel.trim j) :
    Germ ShelfModel.full Prop) = ↑((fun _ => True) ∘ ShelfModel.trim ShelfModel.Stage.first)) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in ShelfModel.full, (D0 (ShelfModel.trim j w)).Response (c0 (ShelfModel.trim j w))
      (Z0 (ShelfModel.trim j w)) (A0 (ShelfModel.trim j w)) (k0 (ShelfModel.trim j w)) (q0 (ShelfModel.trim j w)) = True) ↔
    ∀ᶠ w in ShelfModel.full, (D0 (ShelfModel.trim j w)).Response (c0 (ShelfModel.trim j w))
      (Z0 (ShelfModel.trim j w)) (A0 (ShelfModel.trim j w)) (k0 (ShelfModel.trim j w)) (q0 (ShelfModel.trim j w))
  simp only [eq_iff_iff, iff_true]

theorem trail (r : Hy ℕ) (A : Book) (b : incl origin A) (v : viable A (cost (r + hCapacity))) :
    ∃ t : Trail r, incl A (t.stage Plane.Stage.first) := by
  have ok := window_ok.1
  obtain ⟨j1, D1, c1, Z1, A1, hD1, hc1, hZ1, hA1⟩ := hy_quad_germ desk hDial origin A
  obtain ⟨j2, r2, k2, hr2, hk2⟩ := hy_pair_germ r hCapacity
  let j := j1.joint j2
  have h1 : j1 ≤ j := ShelfModel.Stage.le_joint_left j1 j2
  have h2 : j2 ≤ j := ShelfModel.Stage.le_joint_right j1 j2
  let D0 := fun s => D1 (Reidx.grow h1 s)
  let c0 := fun s => c1 (Reidx.grow h1 s)
  let Z0 := fun s => Z1 (Reidx.grow h1 s)
  let A0 := fun s => A1 (Reidx.grow h1 s)
  let r0 := fun s => r2 (Reidx.grow h2 s)
  let k0 := fun s => k2 (Reidx.grow h2 s)
  have hD : germ j D0 = desk := (germ_reidx j1 j h1 D1).symm.trans hD1
  have hc : germ j c0 = hDial := (germ_reidx j1 j h1 c1).symm.trans hc1
  have hZ : germ j Z0 = origin := (germ_reidx j1 j h1 Z1).symm.trans hZ1
  have hA : germ j A0 = A := (germ_reidx j1 j h1 A1).symm.trans hA1
  have hr : germ j r0 = r := (germ_reidx j2 j h2 r2).symm.trans hr2
  have hk : germ j k0 = hCapacity := (germ_reidx j2 j h2 k2).symm.trans hk2
  have ok_ev : ∀ᶠ s in base j, (c0 s).OK := by rw [← hc] at ok; exact (hyPred_iff _).mp ok
  have b_ev : ∀ᶠ s in base j, Z0 s ⊆ A0 s := by rw [← hZ, ← hA] at b; exact (hyPred₂_iff _).mp b
  have v_ev : ∀ᶠ s in base j, (D0 s).Viable (A0 s) ((c0 s).span (r0 s + k0 s)) := by
    unfold viable cost at v
    rw [← hD, ← hA, ← hc, ← hr, ← hk] at v
    change hyPred₃ _ (germ j D0) (germ j A0)
      (hyMap₂ Clock.span (germ j c0) (hyMap₂ (· + ·) (germ j r0) (germ j k0))) at v
    simp only [hyMap₂_germ, hyPred₃_iff] at v
    exact v
  have htree : ∀ s, ∃ f : List ScrollEnc.Request → Ledger Oracle.Reader,
      ((c0 s).OK ∧ Z0 s ⊆ A0 s ∧ (D0 s).Viable (A0 s) ((c0 s).span (r0 s + k0 s))) →
      (∀ l, A0 s ⊆ f l) ∧
      (∀ a b, a <+: b → f a ⊆ f b) ∧
      ∀ l, l.length ≤ k0 s →
        (D0 s).Viable (f l) 3 ∧
        ∀ q ∈ l, q.Below (c0 s).N → (D0 s).Response (c0 s) (Z0 s) (f l) (r0 s) q := by
    intro s
    by_cases hs : (c0 s).OK ∧ Z0 s ⊆ A0 s ∧ (D0 s).Viable (A0 s) ((c0 s).span (r0 s + k0 s))
    · obtain ⟨f, hf⟩ := Particle.Desk.tree hs.1 hs.2.1 (r0 s) (k0 s) hs.2.2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => A0 s, fun h => (hs h).elim⟩
  choose f0 hf0 using htree
  have hgood : ∀ᶠ s in base j,
      (∀ l, A0 s ⊆ f0 s l) ∧
      (∀ a b, a <+: b → f0 s a ⊆ f0 s b) ∧
      ∀ l, l.length ≤ k0 s →
        (D0 s).Viable (f0 s l) 3 ∧
        ∀ q ∈ l, q.Below (c0 s).N → (D0 s).Response (c0 s) (Z0 s) (f0 s l) (r0 s) q :=
    (ok_ev.and (b_ev.and v_ev)).mono fun s hs => hf0 s hs
  let fApp (lq : Hy (List ScrollEnc.Request)) : Book := hyMap₂ (fun f l => f l) (germ j f0) lq
  let l (jp : Plane.Stage) : Hy (List ScrollEnc.Request) := messages (queue jp)
  have hlo : ∀ lq, incl A (fApp lq) := fun lq => by
    obtain ⟨j', l', hl'⟩ := hy_single_germ lq
    let m := j.joint j'
    have hm1 : j ≤ m := ShelfModel.Stage.le_joint_left j j'
    have hm2 : j' ≤ m := ShelfModel.Stage.le_joint_right j j'
    have hfl : fApp lq = germ m (fun s => f0 (Reidx.grow hm1 s) (l' (Reidx.grow hm2 s))) := by
      unfold fApp; rw [← hl', germ_reidx j m hm1 f0, germ_reidx j' m hm2 l', hyMap₂_germ]
    rw [incl, ← hA, hfl, germ_reidx j m hm1 A0, hyPred₂_iff]
    change ∀ᶠ w in ShelfModel.full,
      A0 (Reidx.grow hm1 (ShelfModel.trim m w)) ⊆
        f0 (Reidx.grow hm1 (ShelfModel.trim m w)) (l' (Reidx.grow hm2 (ShelfModel.trim m w)))
    filter_upwards [(Reidx.grow hm1).eqv, hgood] with w ew hg
    rw [show Reidx.grow hm1 (ShelfModel.trim m w) = ShelfModel.trim j w from ew]
    exact hg.1 _
  have hmono_l : ∀ {a b : Hy (List ScrollEnc.Request)}, hyPred₂ (· <+: ·) a b → incl (fApp a) (fApp b) := by
    intro a b hab
    obtain ⟨j', a', b', ha', hb'⟩ := hy_pair_germ a b
    let m := j.joint j'
    have hm1 : j ≤ m := ShelfModel.Stage.le_joint_left j j'
    have hm2 : j' ≤ m := ShelfModel.Stage.le_joint_right j j'
    have hfa : fApp a = germ m (fun s => f0 (Reidx.grow hm1 s) (a' (Reidx.grow hm2 s))) := by
      unfold fApp; rw [← ha', germ_reidx j m hm1 f0, germ_reidx j' m hm2 a', hyMap₂_germ]
    have hfb : fApp b = germ m (fun s => f0 (Reidx.grow hm1 s) (b' (Reidx.grow hm2 s))) := by
      unfold fApp; rw [← hb', germ_reidx j m hm1 f0, germ_reidx j' m hm2 b', hyMap₂_germ]
    rw [incl, hfa, hfb, hyPred₂_iff]
    rw [← ha', ← hb', hyPred₂_iff] at hab
    change ∀ᶠ w in ShelfModel.full,
      f0 (Reidx.grow hm1 (ShelfModel.trim m w)) (a' (Reidx.grow hm2 (ShelfModel.trim m w))) ⊆
      f0 (Reidx.grow hm1 (ShelfModel.trim m w)) (b' (Reidx.grow hm2 (ShelfModel.trim m w)))
    filter_upwards [(Reidx.grow hm1).eqv, (Reidx.grow hm2).eqv, hgood, hab] with w e1 e2 hg habw
    rw [show Reidx.grow hm1 (ShelfModel.trim m w) = ShelfModel.trim j w from e1,
        show Reidx.grow hm2 (ShelfModel.trim m w) = ShelfModel.trim j' w from e2]
    exact hg.2.1 _ _ habw
  have hlen_l : ∀ jp : Plane.Stage, hyPred₂ (fun ls k => ls.length ≤ k) (l jp) hCapacity := fun jp => by
    have e := queue_short jp
    obtain ⟨j', q', n', k', hq', hn', hk'⟩ := hy_triple_germ (queue jp) hSize hCapacity
    rw [← hq', ← hk', hyPred₂_iff] at e
    unfold l messages
    rw [← hq', ← hn', ← hk', hyMap₂_germ, hyPred₂_iff]
    exact e.mono fun _ hs => by simpa only [List.length_map] using hs
  have hlive_l : ∀ jp : Plane.Stage, viable (fApp (l jp)) (std 3) := fun jp => by
    obtain ⟨j', l', hl'⟩ := hy_single_germ (l jp)
    let m := j.joint j'
    have hm1 : j ≤ m := ShelfModel.Stage.le_joint_left j j'
    have hm2 : j' ≤ m := ShelfModel.Stage.le_joint_right j j'
    have hfl : fApp (l jp) = germ m (fun s => f0 (Reidx.grow hm1 s) (l' (Reidx.grow hm2 s))) := by
      unfold fApp; rw [← hl', germ_reidx j m hm1 f0, germ_reidx j' m hm2 l', hyMap₂_germ]
    rw [viable, ← hD, hfl, germ_reidx j m hm1 D0, ← germ_const m 3, hyPred₃_iff]
    have hlen := hlen_l jp
    rw [← hl', ← hk, hyPred₂_germ_pair] at hlen
    change ∀ᶠ w in ShelfModel.full,
      (D0 (Reidx.grow hm1 (ShelfModel.trim m w))).Viable
        (f0 (Reidx.grow hm1 (ShelfModel.trim m w)) (l' (Reidx.grow hm2 (ShelfModel.trim m w)))) 3
    filter_upwards [(Reidx.grow hm1).eqv, (Reidx.grow hm2).eqv, hgood, hlen] with w e1 e2 hg hlw
    rw [show Reidx.grow hm1 (ShelfModel.trim m w) = ShelfModel.trim j w from e1,
        show Reidx.grow hm2 (ShelfModel.trim m w) = ShelfModel.trim j' w from e2]
    exact (hg.2.2 _ hlw).1
  refine ⟨⟨fun jp => fApp (l jp), ?_, ?_, hlive_l, ?_⟩, hlo _⟩
  · intro ip jp g
    apply hmono_l
    have e := queue_mono g
    obtain ⟨j', a', b', n', ha', hb', hn'⟩ := hy_triple_germ (queue ip) (queue jp) hSize
    rw [← ha', ← hb', hyPred₂_iff] at e
    unfold l messages
    rw [← ha', ← hb', ← hn', hyMap₂_germ, hyMap₂_germ, hyPred₂_iff]
    exact e.mono fun _ hs => hs.map _
  · intro jp
    have e := hlo (l jp)
    obtain ⟨j', z', a', f', hz', ha', hf'⟩ := hy_triple_germ origin A (fApp (l jp))
    rw [incl, ← hz', ← ha', hyPred₂_iff] at b
    rw [incl, ← ha', ← hf', hyPred₂_iff] at e
    rw [incl, ← hz', ← hf', hyPred₂_iff]
    exact (b.and e).mono fun _ ⟨h1, h2⟩ => h1.trans h2
  · intro q small
    obtain ⟨jq, q0, hq0⟩ := hy_single_germ q
    let a0 : ShelfModel.Sample → ShelfModel.Letter := fun s => (ScrollEnc.decode_onto (q0 s)).choose
    have ha_eq : ∀ s, ScrollEnc.decode (a0 s) = q0 s := fun s => (ScrollEnc.decode_onto (q0 s)).choose_spec
    obtain ⟨jp, aj⟩ := queue_hits (germ jq a0)
    have tick : hyPred₂ (fun (c : Clock) (s : ℕ) => c.N = s * s) hDial hSize := by
      obtain ⟨jt, pt, nt, hpt, hnt⟩ := hy_pair_germ precision hSize
      rw [hDial, ← hpt, ← hnt, hyMap₂_germ, hyPred₂_iff]
      exact Eventually.of_forall fun _ => rfl
    obtain ⟨js, n1, z1, h1', hz1'⟩ := hy_pair_germ hSize hHorizonN
    let m := j.joint (jq.joint (js.joint (ShelfModel.Stage.bare jp)))
    have hmj : j ≤ m := ShelfModel.Stage.le_joint_left ..
    have hmq : jq ≤ m := (ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..)
    have hms : js ≤ m := (ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))
    have hmp : ShelfModel.Stage.bare jp ≤ m :=
      (ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))
    let rj := Reidx.grow hmj
    let rq := Reidx.grow hmq
    let rs := Reidx.grow hms
    let rp := Reidx.grow hmp
    let qm := fun s => q0 (rq s)
    let am := fun s => a0 (rq s)
    let nm := fun s => n1 (rs s)
    let zm := fun s => z1 (rs s)
    let scrm := fun s => scrolls (rp s).head
    let lm := fun s => (scrm s).map (ScrollEnc.bundle (nm s))
    have hqm : germ m qm = q := (germ_reidx jq m hmq q0).symm.trans hq0
    have ham : germ m am = germ jq a0 := (germ_reidx jq m hmq a0).symm
    have hnm : germ m nm = hSize := (germ_reidx js m hms n1).symm.trans h1'
    have hzm : germ m zm = hHorizonN := (germ_reidx js m hms z1).symm.trans hz1'
    have hscrm : germ m scrm = queue jp := by
      show germ m (fun s => scrolls (rp s).head) = germ (ShelfModel.Stage.bare jp) (fun s => scrolls s.head)
      exact (germ_reidx (ShelfModel.Stage.bare jp) m hmp (fun s => scrolls s.head)).symm
    have hlm : germ m lm = l jp := by
      unfold l messages; rw [← hnm, ← hscrm, hyMap₂_germ]
    have hDm : germ m (fun s => D0 (rj s)) = desk := (germ_reidx j m hmj D0).symm.trans hD
    have hcm : germ m (fun s => c0 (rj s)) = hDial := (germ_reidx j m hmj c0).symm.trans hc
    have hZm : germ m (fun s => Z0 (rj s)) = origin := (germ_reidx j m hmj Z0).symm.trans hZ
    have hrm : germ m (fun s => r0 (rj s)) = r := (germ_reidx j m hmj r0).symm.trans hr
    have hkm : germ m (fun s => k0 (rj s)) = hCapacity := (germ_reidx j m hmj k0).symm.trans hk
    have hfl : fApp (l jp) = germ m (fun s => f0 (rj s) (lm s)) := by
      unfold fApp; rw [← hlm, germ_reidx j m hmj f0, hyMap₂_germ]
    have hev_ok : ∀ᶠ w in ShelfModel.full, (c0 (rj (ShelfModel.trim m w))).OK := by
      rw [← hcm] at ok; exact (hyPred_iff _).mp ok
    have hev_tick : ∀ᶠ w in ShelfModel.full, (c0 (rj (ShelfModel.trim m w))).N =
        nm (ShelfModel.trim m w) * nm (ShelfModel.trim m w) := by
      rw [← hcm, ← hnm] at tick; exact (hyPred₂_iff _).mp tick
    have hev_len : ∀ᶠ w in ShelfModel.full, (lm (ShelfModel.trim m w)).length ≤ k0 (rj (ShelfModel.trim m w)) := by
      have hl := hlen_l jp; rw [← hlm, ← hkm] at hl; exact (hyPred₂_iff _).mp hl
    have hev_bd : ∀ᶠ w in ShelfModel.full, ∀ b ∈ scrm (ShelfModel.trim m w), b.length ≤ nm (ShelfModel.trim m w) := by
      have h1b := queue_bound jp; rw [← hscrm, ← hzm] at h1b
      have h2b := horizon_le_size; rw [← hzm, ← hnm] at h2b
      filter_upwards [(hyPred₂_iff _).mp h1b, (hyPred₂_iff _).mp h2b] with w hw1 hw2 b hb
      exact (hw1 b hb).trans hw2
    have hev_aj : ∀ᶠ w in ShelfModel.full, am (ShelfModel.trim m w) ∈ (scrm (ShelfModel.trim m w)).flatten := by
      rw [← ham, ← hscrm] at aj; exact (hyPred₂_iff _).mp aj
    have hev_small : ∀ᶠ w in ShelfModel.full, (qm (ShelfModel.trim m w)).Below (nm (ShelfModel.trim m w)) := by
      rw [← hqm, ← hnm] at small; exact (hyPred₂_iff _).mp small
    have hev_good : ∀ᶠ w in ShelfModel.full,
        ∀ ls, ls.length ≤ k0 (rj (ShelfModel.trim m w)) →
          ∀ q' ∈ ls, q'.Below (c0 (rj (ShelfModel.trim m w))).N →
            (D0 (rj (ShelfModel.trim m w))).Response (c0 (rj (ShelfModel.trim m w)))
              (Z0 (rj (ShelfModel.trim m w))) (f0 (rj (ShelfModel.trim m w)) ls)
              (r0 (rj (ShelfModel.trim m w))) q' := by
      filter_upwards [rj.eqv, hgood] with w ew hg ls hls
      have ew' : rj (ShelfModel.trim m w) = ShelfModel.trim j w := ew
      rw [ew'] at hls ⊢
      exact (hg.2.2 ls hls).2
    refine ⟨jp, ?_⟩
    rw [hfl, ← hrm, ← hqm, response_iff_germ hDm hcm hZm]
    change ∀ᶠ w in ShelfModel.full,
      (D0 (rj (ShelfModel.trim m w))).Response (c0 (rj (ShelfModel.trim m w)))
        (Z0 (rj (ShelfModel.trim m w))) (f0 (rj (ShelfModel.trim m w)) (lm (ShelfModel.trim m w)))
        (r0 (rj (ShelfModel.trim m w))) (qm (ShelfModel.trim m w))
    filter_upwards [hev_ok, hev_tick, hev_len, hev_bd, hev_aj, hev_small, hev_good] with
      w hok htk hln hbd haj hsm hgd
    obtain ⟨b, hb, hab⟩ := List.mem_flatten.mp haj
    have hq_eq : qm (ShelfModel.trim m w) = ScrollEnc.decode (am (ShelfModel.trim m w)) := (ha_eq _).symm
    have hres := hgd (lm (ShelfModel.trim m w)) hln (ScrollEnc.bundle (nm (ShelfModel.trim m w)) b)
      (List.mem_map_of_mem hb) (htk.symm ▸ ScrollEnc.bundle_below (hbd b hb))
    exact hres.lift hok (Set.Subset.rfl) le_rfl (hq_eq ▸ ScrollEnc.bundle_contains hab (hq_eq ▸ hsm))

private theorem incl_refl (A : Book) : incl A A := by
  obtain ⟨j, z, hz⟩ := hy_single_germ A
  rw [incl, ← hz, hyPred₂_iff]
  exact Eventually.of_forall fun _ => Set.Subset.rfl

theorem first : Nonempty (Trail hCapacity) := by
  have w := window_ok.2
  have hv : viable origin (cost (hCapacity + hCapacity)) := by
    unfold viable desk origin cost
    obtain ⟨j, p0, w0, n0, hp0, hw0, hn0⟩ := hy_triple_germ precision width hSize
    obtain ⟨j2, c0, k0, hc0, hk0⟩ := hy_pair_germ hDial hCapacity
    let m := j.joint j2
    have h1 : j ≤ m := ShelfModel.Stage.le_joint_left j j2
    have h2 : j2 ≤ m := ShelfModel.Stage.le_joint_right j j2
    have hpc := w
    rw [← hc0, ← hk0, ← hn0, ← hw0,
      germ_reidx j2 m h2 c0, germ_reidx j2 m h2 k0, germ_reidx j m h1 n0,
      germ_reidx j m h1 w0] at hpc
    rw [← hp0, ← hw0, ← hn0, ← hc0, ← hk0,
      germ_reidx j m h1 p0, germ_reidx j m h1 w0, germ_reidx j m h1 n0,
      germ_reidx j2 m h2 c0, germ_reidx j2 m h2 k0]
    simp only [hyMap_germ, hyMap₃_germ]
    rw [hyPred₄_iff] at hpc
    change hyPred₃ (fun (D : Desk Oracle.Reader) (L : Ledger Oracle.Reader) (k : ℕ) => D.Viable L k)
      (germ m _) (germ m _) (hyMap₂ Clock.span (germ m _) (hyMap₂ (· + ·) (germ m _) (germ m _)))
    simp only [hyMap₂_germ, hyPred₃_iff]
    exact hpc.mono fun w hw => Tickets.feasible (p0 ((Reidx.grow h1).run w))
      (w0 ((Reidx.grow h1).run w)) (n0 ((Reidx.grow h1).run w)) hw
  obtain ⟨t, _⟩ := trail hCapacity origin (incl_refl origin) hv
  exact ⟨t⟩

end Conjectures.Bsd.OraclePlateProof.Run

end O06bOracleBridge
-- ===== end Conjectures.Bsd.OraclePlateProof.O06bOracleBridge =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.O06cOracleReady =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete unconditional proof of verbatim `NSA.Oracle.Ready`
(`∃ ω : Oracle.Observer True, Oracle.Spec ω`), part 2/2 (`Observe` + `Ready`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Particle/Observe.lean
- OAI/NumberTheory/EllipticRank/Particle/Ready.lean
-/

noncomputable section O06cOracleReady

namespace Conjectures.Bsd.OraclePlateProof.Run

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Particle
open Conjectures.Bsd.OraclePlateProof.PlaneExt
open Conjectures.Bsd.OraclePlateProof.Oracle
open scoped Classical

/-! ## 5. `Observe` (`EllipticRank/Particle/Observe.lean`) -/

abbrev Vector := Arr Read HReal
abbrev Event := IPred Vector
abbrev Anchor := Hy (Finset Oracle.Reader)
abbrev Calls := Hy (Finset (Oracle.Reader → Prop))

def dedH (A : Book) (P : Hy ((Oracle.Reader → ℝ) → Prop)) : Prop :=
  hyPred₃ (fun (D : Desk Oracle.Reader) (L : Ledger Oracle.Reader) (E : (Oracle.Reader → ℝ) → Prop) =>
    D.Ded L 1 E) desk A P

def pinH (s : Anchor) (v : Hy (Oracle.Reader → ℝ)) : Hy ((Oracle.Reader → ℝ) → Prop) :=
  hyMap₂ (fun sf vf (x : Oracle.Reader → ℝ) => ∀ f ∈ sf, x f = vf f) s v

namespace Trail
variable {r : Hy ℕ} (t : Trail r)

def Knows (P : Hy ((Oracle.Reader → ℝ) → Prop)) : Prop :=
  ∃ i : Plane.Stage, dedH (t.stage i) P

theorem query {s : Anchor} {q : Calls} (hs : Fits s) (hq : Fits q) :
    ∃ i : Plane.Stage, response (t.stage i) r (hyMap₂ Prod.mk s q) := by
  apply t.hit
  have a := Run.size_bound hs
  have b := Run.size_bound hq
  obtain ⟨j, s0, q0, n0, hs0, hq0, hn0⟩ := hy_triple_germ s q hSize
  rw [← hs0, ← hn0, hyPred₂_iff] at a
  rw [← hq0, ← hn0, hyPred₂_iff] at b
  rw [← hs0, ← hq0, ← hn0, hyMap₂_germ, hyPred₂_iff]
  exact (a.and b).mono fun _ h => h

theorem pinned {s : Anchor} (hs : Fits s) : ∃ v : Hy (Oracle.Reader → ℝ), t.Knows (pinH s v) := by
  obtain ⟨i, h⟩ := t.query hs fits_empty
  obtain ⟨j1, D1, c1, Z1, A1, hD1, hc1, hZ1, hA1⟩ := hy_quad_germ desk hDial origin (t.stage i)
  obtain ⟨j2, r2, s2, hr2, hs2⟩ := hy_pair_germ r s
  let j := j1.joint j2
  have h1 : j1 ≤ j := ShelfModel.Stage.le_joint_left j1 j2
  have h2 : j2 ≤ j := ShelfModel.Stage.le_joint_right j1 j2
  let D0 := fun w => D1 (Reidx.grow h1 w)
  let c0 := fun w => c1 (Reidx.grow h1 w)
  let Z0 := fun w => Z1 (Reidx.grow h1 w)
  let A0 := fun w => A1 (Reidx.grow h1 w)
  let r0 := fun w => r2 (Reidx.grow h2 w)
  let s0 := fun w => s2 (Reidx.grow h2 w)
  have hD : germ j D0 = desk := (germ_reidx j1 j h1 D1).symm.trans hD1
  have hc : germ j c0 = hDial := (germ_reidx j1 j h1 c1).symm.trans hc1
  have hZ : germ j Z0 = origin := (germ_reidx j1 j h1 Z1).symm.trans hZ1
  have hA : germ j A0 = t.stage i := (germ_reidx j1 j h1 A1).symm.trans hA1
  have hr : germ j r0 = r := (germ_reidx j2 j h2 r2).symm.trans hr2
  have hs' : germ j s0 = s := (germ_reidx j2 j h2 s2).symm.trans hs2
  have hq_eq : hyMap₂ Prod.mk s (std (∅ : Finset (Oracle.Reader → Prop))) =
      germ j (fun w => (s0 w, (∅ : Finset (Oracle.Reader → Prop)))) := by
    rw [← hs', ← germ_const j (∅ : Finset (Oracle.Reader → Prop)), hyMap₂_germ]
  rw [← hA, ← hr, hq_eq, response_iff_germ hD hc hZ] at h
  have hv : ∀ w, ∃ vw : Oracle.Reader → ℝ,
      ((D0 w).Response (c0 w) (Z0 w) (A0 w) (r0 w) (s0 w, ∅)) →
      (D0 w).Pins (A0 w) (s0 w) vw := by
    intro w
    by_cases hw : (D0 w).Response (c0 w) (Z0 w) (A0 w) (r0 w) (s0 w, ∅)
    · obtain ⟨vw, hp, _⟩ := hw; exact ⟨vw, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun he => (hw he).elim⟩
  choose v0 hv0 using hv
  refine ⟨germ j v0, i, ?_⟩
  unfold dedH pinH
  rw [← hD, ← hA, ← hs', hyMap₂_germ, hyPred₃_iff]
  exact h.mono fun w hw => hv0 w hw

variable {t} {P Q R : Hy ((Oracle.Reader → ℝ) → Prop)}

theorem learns {A : Book} {i : Plane.Stage} (h : incl A (t.stage i)) (p : dedH A P) : t.Knows P := by
  refine ⟨i, ?_⟩
  obtain ⟨j, D0, A0, B0, P0, hD, hA, hB, hP⟩ := hy_quad_germ desk A (t.stage i) P
  rw [incl, ← hA, ← hB, hyPred₂_iff] at h
  rw [dedH, ← hD, ← hA, ← hP, hyPred₃_iff] at p
  rw [dedH, ← hD, ← hB, ← hP, hyPred₃_iff]
  exact (h.and p).mono fun _ ⟨hh, hp⟩ => hp.mono hh

theorem consistent3 (p : t.Knows P) (q : t.Knows Q) (b : t.Knows R) :
    ∃ x : Hy (Oracle.Reader → ℝ),
      hyPred₂ (fun E x => E x) P x ∧
      hyPred₂ (fun E x => E x) Q x ∧
      hyPred₂ (fun E x => E x) R x := by
  obtain ⟨i, p⟩ := p
  obtain ⟨j, q⟩ := q
  obtain ⟨k, b⟩ := b
  let l := planeJoint i (planeJoint j k)
  have vi := t.live l
  have il := t.mono (le_planeJoint_left i (planeJoint j k))
  have jl := t.mono ((le_planeJoint_left j k).trans (le_planeJoint_right i _))
  have kl := t.mono ((le_planeJoint_right j k).trans (le_planeJoint_right i _))
  have pl : dedH (t.stage l) P := by
    obtain ⟨m, D0, A0, B0, P0, hD, hA, hB, hP⟩ := hy_quad_germ desk (t.stage i) (t.stage l) P
    rw [incl, ← hA, ← hB, hyPred₂_iff] at il
    rw [dedH, ← hD, ← hA, ← hP, hyPred₃_iff] at p
    rw [dedH, ← hD, ← hB, ← hP, hyPred₃_iff]
    exact (il.and p).mono fun _ ⟨hh, hp⟩ => hp.mono hh
  have ql : dedH (t.stage l) Q := by
    obtain ⟨m, D0, A0, B0, Q0, hD, hA, hB, hQ⟩ := hy_quad_germ desk (t.stage j) (t.stage l) Q
    rw [incl, ← hA, ← hB, hyPred₂_iff] at jl
    rw [dedH, ← hD, ← hA, ← hQ, hyPred₃_iff] at q
    rw [dedH, ← hD, ← hB, ← hQ, hyPred₃_iff]
    exact (jl.and q).mono fun _ ⟨hh, hq⟩ => hq.mono hh
  have bl : dedH (t.stage l) R := by
    obtain ⟨m, D0, A0, B0, R0, hD, hA, hB, hR⟩ := hy_quad_germ desk (t.stage k) (t.stage l) R
    rw [incl, ← hA, ← hB, hyPred₂_iff] at kl
    rw [dedH, ← hD, ← hA, ← hR, hyPred₃_iff] at b
    rw [dedH, ← hD, ← hB, ← hR, hyPred₃_iff]
    exact (kl.and b).mono fun _ ⟨hh, hb⟩ => hb.mono hh
  obtain ⟨j1, D1, L1, P1, Q1, hD1, hL1, hP1, hQ1⟩ := hy_quad_germ desk (t.stage l) P Q
  obtain ⟨j2, R2, hR2⟩ := hy_single_germ R
  let m := j1.joint j2
  have h1 : j1 ≤ m := ShelfModel.Stage.le_joint_left j1 j2
  have h2 : j2 ≤ m := ShelfModel.Stage.le_joint_right j1 j2
  let D0 := fun w => D1 (Reidx.grow h1 w)
  let L0 := fun w => L1 (Reidx.grow h1 w)
  let P0 := fun w => P1 (Reidx.grow h1 w)
  let Q0 := fun w => Q1 (Reidx.grow h1 w)
  let R0 := fun w => R2 (Reidx.grow h2 w)
  have hD : germ m D0 = desk := (germ_reidx j1 m h1 D1).symm.trans hD1
  have hL : germ m L0 = t.stage l := (germ_reidx j1 m h1 L1).symm.trans hL1
  have hP : germ m P0 = P := (germ_reidx j1 m h1 P1).symm.trans hP1
  have hQ : germ m Q0 = Q := (germ_reidx j1 m h1 Q1).symm.trans hQ1
  have hR : germ m R0 = R := (germ_reidx j2 m h2 R2).symm.trans hR2
  rw [viable, ← hD, ← hL, ← germ_const m 3, hyPred₃_iff] at vi
  rw [dedH, ← hD, ← hL, ← hP, hyPred₃_iff] at pl
  rw [dedH, ← hD, ← hL, ← hQ, hyPred₃_iff] at ql
  rw [dedH, ← hD, ← hL, ← hR, hyPred₃_iff] at bl
  have hex : ∀ w, ∃ x : Oracle.Reader → ℝ,
      ((D0 w).Viable (L0 w) 3 ∧ (D0 w).Ded (L0 w) 1 (P0 w) ∧
        (D0 w).Ded (L0 w) 1 (Q0 w) ∧ (D0 w).Ded (L0 w) 1 (R0 w)) →
      P0 w x ∧ Q0 w x ∧ R0 w x := by
    intro w
    by_cases hw : (D0 w).Viable (L0 w) 3 ∧ (D0 w).Ded (L0 w) 1 (P0 w) ∧
        (D0 w).Ded (L0 w) 1 (Q0 w) ∧ (D0 w).Ded (L0 w) 1 (R0 w)
    · obtain ⟨x, hx⟩ := hw.1.witness (hw.2.1.pair (hw.2.2.1.pair hw.2.2.2)) le_rfl
      exact ⟨x, fun _ => hx⟩
    · exact ⟨fun _ => 0, fun h => (hw h).elim⟩
  choose x0 hx0 using hex
  have hev := (vi.and (pl.and (ql.and bl))).mono fun w hw => hx0 w hw
  refine ⟨germ m x0, ?_, ?_, ?_⟩
  · rw [← hP, hyPred₂_iff]; exact hev.mono fun _ h => h.1
  · rw [← hQ, hyPred₂_iff]; exact hev.mono fun _ h => h.2.1
  · rw [← hR, hyPred₂_iff]; exact hev.mono fun _ h => h.2.2

theorem consistent (p : t.Knows P) (q : t.Knows Q) :
    ∃ x : Hy (Oracle.Reader → ℝ),
      hyPred₂ (fun E x => E x) P x ∧ hyPred₂ (fun E x => E x) Q x :=
  let ⟨x, a, b, _⟩ := consistent3 p q q; ⟨x, a, b⟩

def atCost (f : Read) (a : Hy ℝ) : Hy ((Oracle.Reader → ℝ) → Prop) :=
  hyMap₂ (fun r av (x : Oracle.Reader → ℝ) => x r = av) (readAsReader f) a

variable (t)

theorem atExists (f : Read) : ∃ a : Hy ℝ, t.Knows (atCost f a) := by
  obtain ⟨v, i, h⟩ := t.pinned (fits_singleton (readAsReader f))
  refine ⟨hyMap₂ (fun vf r => vf r) v (readAsReader f), i, ?_⟩
  obtain ⟨j, D0, L0, v0, r0, hD, hL, hv, hr⟩ := hy_quad_germ desk (t.stage i) v (readAsReader f)
  unfold dedH pinH at h
  rw [← hD, ← hL, ← hr, ← hv, hyMap_germ, hyMap₂_germ, hyPred₃_iff] at h
  unfold dedH atCost
  rw [← hD, ← hL, ← hr, ← hv, hyMap₂_germ, hyMap₂_germ, hyPred₃_iff]
  exact h.mono fun _ he => he.implies fun _ hx => hx _ (Finset.mem_singleton_self _)

def residual (f : Read) : Hy ℝ := (t.atExists f).choose

theorem exactCost (f : Read) : t.Knows (atCost f (t.residual f)) := (t.atExists f).choose_spec

theorem at_pin {s : Anchor} {v : Hy (Oracle.Reader → ℝ)} (p : t.Knows (pinH s v))
    (f : Read) (hf : hyPred₂ (fun (r : Oracle.Reader) (sf : Finset Oracle.Reader) => r ∈ sf)
      (readAsReader f) s) :
    t.residual f = hyMap₂ (fun vf r => vf r) v (readAsReader f) := by
  obtain ⟨x, a, b⟩ := consistent p (t.exactCost f)
  obtain ⟨j, s0, v0, r0, x0, hs, hv, hr, hx⟩ := hy_quad_germ s v (readAsReader f) x
  obtain ⟨j2, a0, ha⟩ := hy_single_germ (t.residual f)
  let m := j.joint j2
  have h1 : j ≤ m := ShelfModel.Stage.le_joint_left j j2
  have h2 : j2 ≤ m := ShelfModel.Stage.le_joint_right j j2
  rw [pinH, ← hs, ← hv, ← hx, germ_reidx j m h1 s0, germ_reidx j m h1 v0, germ_reidx j m h1 x0,
    hyMap₂_germ, hyPred₂_iff] at a
  rw [atCost, ← hr, ← hx, ← ha, germ_reidx j m h1 r0, germ_reidx j m h1 x0, germ_reidx j2 m h2 a0,
    hyMap₂_germ, hyPred₂_iff] at b
  rw [← hr, ← hs, germ_reidx j m h1 r0, germ_reidx j m h1 s0, hyPred₂_iff] at hf
  rw [← ha, ← hv, ← hr, germ_reidx j2 m h2 a0, germ_reidx j m h1 v0, germ_reidx j m h1 r0,
    hyMap₂_germ, germ_eq]
  filter_upwards [a, b, hf] with w hw1 hw2 hw3
  exact hw2.symm.trans (hw1 _ hw3)

/-- Verbatim `Oracle.Observer True` (with `u ⊆ w` intact!). -/
def observer : Observer True where
  eval f := precision - t.residual f
  realize s u hs hu := by
    obtain ⟨v, p⟩ := t.pinned hs
    let T : Hy ((Oracle.Reader → ℝ) → Prop) :=
      hyMap₃ (fun (a b : ℝ) (uw : Oracle.World) (x : Oracle.Reader → ℝ) =>
        ∃ σ : Oracle.Form,
          Oracle.Supports σ (fun w => (w.card : ℝ) ≤ b ∧ uw ⊆ w) ∧
          ∀ f, σ f = a - x f) precision width u
    have k : t.Knows T := by
      apply learns (t.low Plane.Stage.first)
      have nw := Run.size_bound hu
      obtain ⟨j, p0, w0, n0, u0, hp, hw, hn, hu0⟩ := hy_quad_germ precision width hSize u
      rw [← hu0, ← hn, hyPred₂_iff] at nw
      unfold dedH desk origin
      dsimp only [T]
      rw [← hp, ← hw, ← hn, ← hu0]
      simp only [hyMap_germ, hyMap₃_germ, hyPred₃_iff]
      exact nw.mono fun _ hnw => Tickets.honored _ _ _ Set.Subset.rfl _ hnw
    obtain ⟨x, hx, g⟩ := consistent p k
    obtain ⟨j, p0, w0, u0, x0, hp, hw, hu0, hx0⟩ := hy_quad_germ precision width u x
    dsimp only [T] at g
    rw [← hp, ← hw, ← hu0, ← hx0, hyMap₃_germ, hyPred₂_iff] at g
    have hσ_ex : ∀ w, ∃ σ : Oracle.Form,
        (∃ σ' : Oracle.Form, Oracle.Supports σ' (fun z => (z.card : ℝ) ≤ w0 w ∧ u0 w ⊆ z) ∧
          ∀ f, σ' f = p0 w - x0 w f) →
        Oracle.Supports σ (fun z => (z.card : ℝ) ≤ w0 w ∧ u0 w ⊆ z) ∧
          ∀ f, σ f = p0 w - x0 w f := by
      intro w
      by_cases h : ∃ σ' : Oracle.Form, Oracle.Supports σ' (fun z => (z.card : ℝ) ≤ w0 w ∧ u0 w ⊆ z) ∧
          ∀ f, σ' f = p0 w - x0 w f
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun he => (h he).elim⟩
    choose σ0 hσ0 using hσ_ex
    have hσ_good := g.mono fun w hw => hσ0 w hw
    refine ⟨germ j σ0, ?_, fun _ => ?_, ?_⟩
    · rw [hyPred_iff]
      exact hσ_good.mono fun _ h => h.1.mono (fun _ _ => trivial)
    · rw [← hw, ← hu0, hyPred₃_iff]
      exact hσ_good.mono fun _ h => h.1
    · intro f hf
      rw [t.at_pin p f hf]
      obtain ⟨j2, r0, v0, s0, hr, hv, hs⟩ := hy_triple_germ (readAsReader f) v s
      let m := j.joint j2
      have h1 : j ≤ m := ShelfModel.Stage.le_joint_left j j2
      have h2 : j2 ≤ m := ShelfModel.Stage.le_joint_right j j2
      rw [pinH, ← hs, ← hv, ← hx0, germ_reidx j2 m h2 s0, germ_reidx j2 m h2 v0, germ_reidx j m h1 x0,
        hyMap₂_germ, hyPred₂_iff] at hx
      rw [← hr, ← hs, germ_reidx j2 m h2 r0, germ_reidx j2 m h2 s0, hyPred₂_iff] at hf
      rw [← hp, ← hv, ← hr, germ_reidx j m h1 p0, germ_reidx j2 m h2 v0, germ_reidx j2 m h2 r0,
        germ_reidx j m h1 σ0]
      simp only [hyMap₂_germ]
      change hyMap₂ (· - ·) (germ m (fun w => p0 (Reidx.grow h1 w)))
          (germ m (fun w => v0 (Reidx.grow h2 w) (r0 (Reidx.grow h2 w)))) = _
      rw [hyMap₂_germ, germ_eq]
      change ∀ᶠ w in ShelfModel.full,
        p0 (Reidx.grow h1 (ShelfModel.trim m w)) - v0 (Reidx.grow h2 (ShelfModel.trim m w)) (r0 (Reidx.grow h2 (ShelfModel.trim m w))) =
        σ0 (Reidx.grow h1 (ShelfModel.trim m w)) (r0 (Reidx.grow h2 (ShelfModel.trim m w)))
      filter_upwards [grow_eqv h1, hσ_good, hx, hf] with w e1 hg hhx hhf
      have hg' : Oracle.Supports (σ0 (Reidx.grow h1 (ShelfModel.trim m w)))
          (fun z => (z.card : ℝ) ≤ w0 (Reidx.grow h1 (ShelfModel.trim m w)) ∧
            u0 (Reidx.grow h1 (ShelfModel.trim m w)) ⊆ z) ∧
          ∀ f', σ0 (Reidx.grow h1 (ShelfModel.trim m w)) f' =
            p0 (Reidx.grow h1 (ShelfModel.trim m w)) - x0 (Reidx.grow h1 (ShelfModel.trim m w)) f' := by
        rw [e1]; exact hg
      rw [hg'.2, hhx _ hhf]

end Trail

/-! ## 6. `Ready` (`EllipticRank/Particle/Ready.lean`) -/

def lost (f : Read) : Hy ((Oracle.Reader → ℝ) → Prop) :=
  hyMap₂ (fun (c : Clock) (r : Oracle.Reader) (x : Oracle.Reader → ℝ) => ¬ (1 < x r ∧ x r < c.M))
    hDial (readAsReader f)

def won (a f : Read) : Hy ((Oracle.Reader → ℝ) → Prop) :=
  hyMap₃ (fun (c : Clock) (ra rf : Oracle.Reader) (x : Oracle.Reader → ℝ) => x ra ≤ (1 + c.e) * x rf)
    hDial (readAsReader a) (readAsReader f)

namespace Trail
variable {r : Hy ℕ} {t : Trail r} {a f : Read}

theorem loses (h : t.Knows (lost f)) : ¬ Oracle.Box (t.observer.eval f) := by
  obtain ⟨x, e, b⟩ := consistent (t.exactCost f) h
  unfold Oracle.Box Oracle.ceiling
  change ¬ (1 < precision - (precision - t.residual f) ∧ precision - (precision - t.residual f) < hexp precision)
  rw [sub_sub_cancel]
  obtain ⟨j, c0, p0, r0, x0, hc, hp, hr, hx⟩ := hy_quad_germ hDial precision (readAsReader f) x
  obtain ⟨j2, a0, ha⟩ := hy_single_germ (t.residual f)
  let m := j.joint j2
  have h1 : j ≤ m := ShelfModel.Stage.le_joint_left j j2
  have h2 : j2 ≤ m := ShelfModel.Stage.le_joint_right j j2
  have hM : ∀ᶠ w in base m, (c0 (Reidx.grow h1 w)).M = Real.exp (p0 (Reidx.grow h1 w)) := by
    obtain ⟨jt, pt, nt, hpt, hnt⟩ := hy_pair_germ precision hSize
    have hD_eq : hDial = hyMap₂ schedule precision hSize := rfl
    have heq : hyMap Clock.M hDial = hexp precision := by
      rw [hD_eq, ← hpt, ← hnt, hexp, hyMap₂_germ, hyMap_germ, hyMap_germ]; rfl
    rw [← hc, ← hp, germ_reidx j m h1 c0, germ_reidx j m h1 p0, hexp, hyMap_germ, hyMap_germ, germ_eq] at heq
    exact heq
  rw [atCost, ← hr, ← hx, ← ha, germ_reidx j m h1 r0, germ_reidx j m h1 x0, germ_reidx j2 m h2 a0,
    hyMap₂_germ, hyPred₂_iff] at e
  rw [lost, ← hc, ← hr, ← hx, germ_reidx j m h1 c0, germ_reidx j m h1 r0, germ_reidx j m h1 x0,
    hyMap₂_germ, hyPred₂_iff] at b
  intro ⟨hlo, hhi⟩
  rw [← ha, show (1 : Hy ℝ) = germ m (fun _ => (1 : ℝ)) from (germ_const m 1).symm,
    germ_reidx j2 m h2 a0] at hlo
  change hyPred₂ (· < ·) _ _ at hlo
  rw [hyPred₂_iff] at hlo
  rw [← ha, ← hp, hexp, germ_reidx j2 m h2 a0, germ_reidx j m h1 p0, hyMap_germ] at hhi
  change hyPred₂ (· < ·) _ _ at hhi
  rw [hyPred₂_iff] at hhi
  have := (hlo.and (hhi.and (hM.and (e.and b)))).exists
  obtain ⟨w, hwlo, hwhi, hwM, hwe, hwb⟩ := this
  exact hwb ⟨hwe.symm ▸ hwlo, hwM.symm ▸ hwe.symm ▸ hwhi⟩

theorem wins (h : t.Knows (won a f)) : Oracle.Wins (t.observer.eval a) (t.observer.eval f) := by
  obtain ⟨x, e, g, b⟩ := consistent3 (t.exactCost a) (t.exactCost f) h
  unfold Oracle.Wins
  change precision - (precision - t.residual a) ≤
    (1 + 1 / precision ^ 2) * (precision - (precision - t.residual f))
  rw [sub_sub_cancel, sub_sub_cancel]
  obtain ⟨j1, c0, p0, ra0, rf0, hc, hp, hra, hrf⟩ := hy_quad_germ hDial precision (readAsReader a) (readAsReader f)
  obtain ⟨j2, x0, aa0, af0, hx, haa, haf⟩ := hy_triple_germ x (t.residual a) (t.residual f)
  let m := j1.joint j2
  have h1 : j1 ≤ m := ShelfModel.Stage.le_joint_left j1 j2
  have h2 : j2 ≤ m := ShelfModel.Stage.le_joint_right j1 j2
  have he : ∀ᶠ w in base m, (c0 (Reidx.grow h1 w)).e = 1 / (p0 (Reidx.grow h1 w)) ^ 2 := by
    obtain ⟨jt, pt, nt, hpt, hnt⟩ := hy_pair_germ precision hSize
    have heq : hyMap Clock.e hDial = hyMap (fun p : ℝ => 1 / p ^ 2) precision := by
      rw [hDial, ← hpt, ← hnt, hyMap₂_germ, hyMap_germ, hyMap_germ]; rfl
    rw [← hc, ← hp, germ_reidx j1 m h1 c0, germ_reidx j1 m h1 p0, hyMap_germ, hyMap_germ, germ_eq] at heq
    exact heq
  rw [atCost, ← hra, ← hx, ← haa, germ_reidx j1 m h1 ra0, germ_reidx j2 m h2 x0, germ_reidx j2 m h2 aa0,
    hyMap₂_germ, hyPred₂_iff] at e
  rw [atCost, ← hrf, ← hx, ← haf, germ_reidx j1 m h1 rf0, germ_reidx j2 m h2 x0, germ_reidx j2 m h2 af0,
    hyMap₂_germ, hyPred₂_iff] at g
  rw [won, ← hc, ← hra, ← hrf, ← hx, germ_reidx j1 m h1 c0, germ_reidx j1 m h1 ra0,
    germ_reidx j1 m h1 rf0, germ_reidx j2 m h2 x0, hyMap₃_germ, hyPred₂_iff] at b
  rw [← haa, ← haf, ← hp, germ_reidx j2 m h2 aa0, germ_reidx j2 m h2 af0, germ_reidx j1 m h1 p0]
  have hrhs : (1 + 1 / (germ m (fun w => p0 (Reidx.grow h1 w))) ^ 2) * germ m (fun w => af0 (Reidx.grow h2 w)) =
      germ m (fun w => (1 + 1 / (p0 (Reidx.grow h1 w)) ^ 2) * af0 (Reidx.grow h2 w)) := by
    have hp2 : (germ m (fun w => p0 (Reidx.grow h1 w))) ^ 2 = germ m (fun w => (p0 (Reidx.grow h1 w)) ^ 2) := by
      rw [pow_two]; change hyMap₂ (· * ·) _ _ = _; rw [hyMap₂_germ]; congr 1; funext w; rw [pow_two]
    rw [hp2, show (1 : Hy ℝ) = germ m (fun _ => (1 : ℝ)) from (germ_const m 1).symm]
    change hyMap₂ (· * ·) (hyMap₂ (· + ·) (germ m _) (hyMap₂ (· / ·) (germ m _) (germ m _))) (germ m _) = _
    simp only [hyMap₂_germ]
  rw [hrhs]
  change hyPred₂ (· ≤ ·) _ _
  rw [hyPred₂_iff]
  filter_upwards [he, e, g, b] with w hwe hwa hwf hwb
  rw [← hwa, ← hwf, ← hwe]; exact hwb

end Trail

def WonP (A : Book) (m : Hy (Oracle.Reader → Prop)) (a : Hy Oracle.Reader) : Prop :=
  hyPred₂ (fun (mp : Oracle.Reader → Prop) (r : Oracle.Reader) => mp r) m a ∧
  ∀ f : Read, hyPred₂ (fun (mp : Oracle.Reader → Prop) (r : Oracle.Reader) => mp r) m (readAsReader f) →
    dedH A (hyMap₃ (fun (c : Clock) (ra rf : Oracle.Reader) (x : Oracle.Reader → ℝ) => x ra ≤ (1 + c.e) * x rf)
      hDial a (readAsReader f))

def Escape (r : Hy ℕ) (s : Anchor) (v : Hy (Oracle.Reader → ℝ))
    (m : Hy (Oracle.Reader → Prop)) : Prop :=
  ∃ B : Book, incl origin B ∧ viable B (cost r) ∧ dedH B (pinH s v) ∧
    ∃ f : Hy Oracle.Reader,
      hyPred₂ (fun (mp : Oracle.Reader → Prop) (rf : Oracle.Reader) => mp rf) m f ∧
      dedH B (hyMap₂ (fun (c : Clock) (rf : Oracle.Reader) (x : Oracle.Reader → ℝ) => ¬ (1 < x rf ∧ x rf < c.M)) hDial f)

theorem Trail.spec (t : Trail hCapacity) : Oracle.Spec t.observer where
  opt q hq h := by
    obtain ⟨s, hs, guard⟩ := h
    obtain ⟨i, g⟩ := t.query hs hq
    -- Unpack `g : response (t.stage i) hCapacity (s, q)` on a single stage `j`
    obtain ⟨j1, D1, c1, Z1, A1, hD1, hc1, hZ1, hA1⟩ := hy_quad_germ desk hDial origin (t.stage i)
    obtain ⟨j2, k2, s2, q2, hk2, hs2, hq2⟩ := hy_triple_germ hCapacity s q
    let j := j1.joint j2
    have h1 : j1 ≤ j := ShelfModel.Stage.le_joint_left j1 j2
    have h2 : j2 ≤ j := ShelfModel.Stage.le_joint_right j1 j2
    let D0 := fun w => D1 (Reidx.grow h1 w)
    let c0 := fun w => c1 (Reidx.grow h1 w)
    let Z0 := fun w => Z1 (Reidx.grow h1 w)
    let A0 := fun w => A1 (Reidx.grow h1 w)
    let k0 := fun w => k2 (Reidx.grow h2 w)
    let s0 := fun w => s2 (Reidx.grow h2 w)
    let q0 := fun w => q2 (Reidx.grow h2 w)
    have hD : germ j D0 = desk := (germ_reidx j1 j h1 D1).symm.trans hD1
    have hc : germ j c0 = hDial := (germ_reidx j1 j h1 c1).symm.trans hc1
    have hZ : germ j Z0 = origin := (germ_reidx j1 j h1 Z1).symm.trans hZ1
    have hA : germ j A0 = t.stage i := (germ_reidx j1 j h1 A1).symm.trans hA1
    have hk : germ j k0 = hCapacity := (germ_reidx j2 j h2 k2).symm.trans hk2
    have hs' : germ j s0 = s := (germ_reidx j2 j h2 s2).symm.trans hs2
    have hq' : germ j q0 = q := (germ_reidx j2 j h2 q2).symm.trans hq2
    rw [← hA, ← hk, ← hs', ← hq', hyMap₂_germ, response_iff_germ hD hc hZ] at g
    have hv : ∀ w, ∃ vw : Oracle.Reader → ℝ,
        (D0 w).Response (c0 w) (Z0 w) (A0 w) (k0 w) (s0 w, q0 w) →
        (D0 w).Pins (A0 w) (s0 w) vw ∧
        ∀ m ∈ q0 w, (∃ f, m f) →
          (D0 w).Answer (c0 w) (A0 w) m ∨
          ∃ B, Z0 w ⊆ B ∧ (D0 w).Viable B ((c0 w).span (k0 w)) ∧
            (D0 w).Pins B (s0 w) vw ∧ (D0 w).Break (c0 w) B m := by
      intro w
      by_cases hw : (D0 w).Response (c0 w) (Z0 w) (A0 w) (k0 w) (s0 w, q0 w)
      · obtain ⟨vw, hpw⟩ := hw; exact ⟨vw, fun _ => hpw⟩
      · exact ⟨fun _ => 0, fun he => (hw he).elim⟩
    choose v0 hv0 using hv
    have hresp := g.mono fun w hw => hv0 w hw
    have hp : t.Knows (pinH s (germ j v0)) := by
      refine ⟨i, ?_⟩
      unfold dedH pinH
      rw [← hD, ← hA, ← hs', hyMap₂_germ, hyPred₃_iff]
      exact hresp.mono fun _ h => h.1
    -- For every w and m ∈ q0 w, Answer holds eventually (else Escape gives a counterexample observer)
    have h_all_ans : ∀ᶠ w in base j,
        ∀ m ∈ q0 w, (∃ f, m f) → (D0 w).Answer (c0 w) (A0 w) m := by
      by_contra hnot
      have hbad : ∀ᶠ w in base j, ∃ m ∈ q0 w, (∃ f, m f) ∧ ¬ (D0 w).Answer (c0 w) (A0 w) m :=
        (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))).mp
          (Eventually.of_forall fun w => by
            by_cases h : ∀ m ∈ q0 w, (∃ f, m f) → (D0 w).Answer (c0 w) (A0 w) m
            · exact Or.inl h
            · push Not at h; exact Or.inr h) |>.resolve_left hnot
      have hbr : ∀ w, ∃ (mw : Oracle.Reader → Prop) (Bw : Ledger Oracle.Reader) (fw : Oracle.Reader),
          ((D0 w).Pins (A0 w) (s0 w) (v0 w) ∧
            (∀ m ∈ q0 w, (∃ f, m f) → (D0 w).Answer (c0 w) (A0 w) m ∨
              ∃ B, Z0 w ⊆ B ∧ (D0 w).Viable B ((c0 w).span (k0 w)) ∧
                (D0 w).Pins B (s0 w) (v0 w) ∧ (D0 w).Break (c0 w) B m)) →
          (∃ m ∈ q0 w, (∃ f, m f) ∧ ¬ (D0 w).Answer (c0 w) (A0 w) m) →
          mw ∈ q0 w ∧ Z0 w ⊆ Bw ∧ (D0 w).Viable Bw ((c0 w).span (k0 w)) ∧
            (D0 w).Pins Bw (s0 w) (v0 w) ∧ mw fw ∧
            (D0 w).Ded Bw 1 (fun x => ¬ (1 < x fw ∧ x fw < (c0 w).M)) := by
        intro w
        by_cases h1w : ((D0 w).Pins (A0 w) (s0 w) (v0 w) ∧
            (∀ m ∈ q0 w, (∃ f, m f) → (D0 w).Answer (c0 w) (A0 w) m ∨
              ∃ B, Z0 w ⊆ B ∧ (D0 w).Viable B ((c0 w).span (k0 w)) ∧
                (D0 w).Pins B (s0 w) (v0 w) ∧ (D0 w).Break (c0 w) B m))
        · by_cases h2w : ∃ m ∈ q0 w, (∃ f, m f) ∧ ¬ (D0 w).Answer (c0 w) (A0 w) m
          · obtain ⟨mw, hmq, hne, hna⟩ := h2w
            obtain ⟨Bw, hZB, hVB, hPB, fw, hmf, hdl⟩ := (h1w.2 mw hmq hne).resolve_left hna
            exact ⟨mw, Bw, fw, fun _ _ => ⟨hmq, hZB, hVB, hPB, hmf, hdl⟩⟩
          · exact ⟨fun _ => False, ∅, fun _ => 0, fun _ h => (h2w h).elim⟩
        · exact ⟨fun _ => False, ∅, fun _ => 0, fun h _ => (h1w h).elim⟩
      choose m0 B0 f0 hbm using hbr
      have hev_bm := (hresp.and hbad).mono fun w ⟨h1, h2⟩ => hbm w h1 h2
      let mMenu : Menu := liftConst tok_menu (germ j m0)
      let fRead : Read := liftConst tok_read (germ j f0)
      let BBook : Book := germ j B0
      have hm_in : hyPred₂ (fun (mp : Oracle.Reader → Prop) (sf : Finset (Oracle.Reader → Prop)) => mp ∈ sf)
          (dropConst tok_menu mMenu) q := by
        rw [dropConst_liftConst, ← hq', hyPred₂_iff]
        exact hev_bm.mono fun _ h => h.1
      have hB_low : incl origin BBook := by
        rw [incl, ← hZ, hyPred₂_iff]; exact hev_bm.mono fun _ h => h.2.1
      have hB_via : viable BBook (cost (std 0 + hCapacity)) := by
        unfold viable cost
        rw [← hD, ← hc, ← germ_const j 0, ← hk]
        change hyPred₃ _ (germ j D0) (germ j B0)
          (hyMap₂ Clock.span (germ j c0) (hyMap₂ (· + ·) (germ j fun _ => 0) (germ j k0)))
        simp only [hyMap₂_germ, hyPred₃_iff]
        exact hev_bm.mono fun _ h => by simpa only [zero_add] using h.2.2.1
      obtain ⟨u, hlift⟩ := trail (std 0) BBook hB_low hB_via
      have h_agree : ∀ f : Read,
          hyPred₂ (fun (r : Oracle.Reader) (sf : Finset Oracle.Reader) => r ∈ sf) (readAsReader f) s →
          u.observer.eval f = t.observer.eval f := by
        intro f hf
        have hpin_u : u.Knows (pinH s (germ j v0)) := by
          apply Trail.learns hlift
          unfold dedH pinH
          rw [← hD, ← hs', hyMap₂_germ, hyPred₃_iff]
          exact hev_bm.mono fun _ h => h.2.2.2.1
        change precision - u.residual f = precision - t.residual f
        rw [u.at_pin hpin_u f hf, t.at_pin hp f hf]
      have hf_in_m : Truth (ieval mMenu fRead) := by
        rw [Truth_ieval_menu, dropConst_liftConst, readAsReader_eq_drop, dropConst_liftConst, hyPred₂_iff]
        exact hev_bm.mono fun _ h => h.2.2.2.2.1
      have hf_lost : u.Knows (lost fRead) := by
        apply Trail.learns hlift
        unfold dedH lost
        rw [← hD, ← hc, readAsReader_eq_drop, dropConst_liftConst, hyMap₂_germ, hyPred₃_iff]
        exact hev_bm.mono fun _ h => h.2.2.2.2.2
      exact (u.loses hf_lost) ((guard u.observer h_agree mMenu hm_in).2 fRead hf_in_m)
    -- Extract the choice function `pick0 w m` for every `w` and `m ∈ q0 w`
    have hpick_ex : ∀ w, ∃ pw : (Oracle.Reader → Prop) → Oracle.Reader,
        (∀ m ∈ q0 w, (∃ f, m f) → (D0 w).Answer (c0 w) (A0 w) m) →
        ∀ m ∈ q0 w, (∃ f, m f) →
          m (pw m) ∧ ∀ f, m f → (D0 w).Ded (A0 w) 1 (fun x => x (pw m) ≤ (1 + (c0 w).e) * x f) := by
      intro w
      by_cases hw : ∀ m ∈ q0 w, (∃ f, m f) → (D0 w).Answer (c0 w) (A0 w) m
      · have hpw : ∀ m : Oracle.Reader → Prop, ∃ a : Oracle.Reader,
            (m ∈ q0 w ∧ (∃ f, m f)) →
              m a ∧ ∀ f, m f → (D0 w).Ded (A0 w) 1 (fun x => x a ≤ (1 + (c0 w).e) * x f) := by
          intro m
          by_cases hm : m ∈ q0 w ∧ (∃ f, m f)
          · obtain ⟨a, ha⟩ := hw m hm.1 hm.2; exact ⟨a, fun _ => ha⟩
          · exact ⟨fun _ => 0, fun h => (hm h).elim⟩
        choose pw hpw' using hpw
        exact ⟨pw, fun _ m hmq hne => hpw' m ⟨hmq, hne⟩⟩
      · exact ⟨fun _ _ => 0, fun h => (hw h).elim⟩
    choose pick0 hpick0 using hpick_ex
    have hev_pick := h_all_ans.mono fun w hw => hpick0 w hw
    let p : Arr Menu Read := liftConst tok_pick (germ j pick0)
    refine ⟨p, fun m hm => ?_⟩
    have hm_ne : ∃ f : Read, Truth (ieval m f) := (guard t.observer (fun _ _ => rfl) m hm).1
    obtain ⟨fex, hfex⟩ := hm_ne
    rw [Truth_ieval_menu] at hfex
    have hm_drop : hyPred₂ (fun (mp : Oracle.Reader → Prop) (sf : Finset (Oracle.Reader → Prop)) => mp ∈ sf)
        (dropConst tok_menu m) q := hm
    obtain ⟨j3, m3, f3, hm3, hf3⟩ := hy_pair_germ (dropConst tok_menu m) (readAsReader fex)
    let km := j.joint j3
    have hk1 : j ≤ km := ShelfModel.Stage.le_joint_left j j3
    have hk2 : j3 ≤ km := ShelfModel.Stage.le_joint_right j j3
    rw [← hm3, ← hf3, germ_reidx j3 km hk2 m3, germ_reidx j3 km hk2 f3, hyPred₂_iff] at hfex
    rw [← hm3, ← hq', germ_reidx j3 km hk2 m3, germ_reidx j km hk1 q0, hyPred₂_iff] at hm_drop
    have hpm_eq : readAsReader (ieval p m) =
        germ km (fun w => pick0 (Reidx.grow hk1 w) (m3 (Reidx.grow hk2 w))) := by
      rw [readAsReader_ieval_pick, dropConst_liftConst, ← hm3,
        germ_reidx j km hk1 pick0, germ_reidx j3 km hk2 m3, hyMap₂_germ]
    have hpm_good : ∀ᶠ w in ShelfModel.full,
        let w1 := Reidx.grow hk1 (ShelfModel.trim km w)
        let w2 := Reidx.grow hk2 (ShelfModel.trim km w)
        m3 w2 (pick0 w1 (m3 w2)) ∧
        ∀ f', m3 w2 f' → (D0 w1).Ded (A0 w1) 1 (fun x => x (pick0 w1 (m3 w2)) ≤ (1 + (c0 w1).e) * x f') := by
      filter_upwards [grow_eqv hk1, hev_pick, hm_drop, hfex] with w e1 hp' hmi hfe
      change m3 (Reidx.grow hk2 (ShelfModel.trim km w)) ∈ q0 (Reidx.grow hk1 (ShelfModel.trim km w)) at hmi
      change m3 (Reidx.grow hk2 (ShelfModel.trim km w)) (f3 (Reidx.grow hk2 (ShelfModel.trim km w))) at hfe
      change ∀ m ∈ q0 (ShelfModel.trim j w), (∃ f, m f) → _ at hp'
      rw [e1] at hmi ⊢
      exact hp' _ hmi ⟨_, hfe⟩
    constructor
    · rw [Truth_ieval_menu, hpm_eq, ← hm3, germ_reidx j3 km hk2 m3, hyPred₂_iff]
      exact hpm_good.mono fun _ h => h.1
    · intro f hf
      rw [Truth_ieval_menu] at hf
      apply Trail.wins
      refine ⟨i, ?_⟩
      obtain ⟨j4, f4, hf4⟩ := hy_single_germ (readAsReader f)
      let km' := km.joint j4
      have hkm1 : km ≤ km' := ShelfModel.Stage.le_joint_left km j4
      have hkm2 : j4 ≤ km' := ShelfModel.Stage.le_joint_right km j4
      have h1' : j ≤ km' := hk1.trans hkm1
      have h2' : j3 ≤ km' := hk2.trans hkm1
      rw [← hm3, ← hf4, germ_reidx j3 km' h2' m3, germ_reidx j4 km' hkm2 f4, hyPred₂_iff] at hf
      unfold dedH won
      rw [← hD, ← hA, ← hc, hpm_eq, ← hf4,
        germ_reidx j km' h1' D0, germ_reidx j km' h1' A0, germ_reidx j km' h1' c0,
        germ_reidx km km' hkm1 _, germ_reidx j4 km' hkm2 f4, hyMap₃_germ, hyPred₃_iff]
      change ∀ᶠ w in ShelfModel.full,
        let w1 := Reidx.grow h1' (ShelfModel.trim km' w)
        let w2 := Reidx.grow h2' (ShelfModel.trim km' w)
        let w4 := Reidx.grow hkm2 (ShelfModel.trim km' w)
        (D0 w1).Ded (A0 w1) 1 (fun x =>
          x (pick0 (Reidx.grow hk1 (Reidx.grow hkm1 (ShelfModel.trim km' w)))
              (m3 (Reidx.grow hk2 (Reidx.grow hkm1 (ShelfModel.trim km' w))))) ≤
            (1 + (c0 w1).e) * x (f4 w4))
      filter_upwards [grow_eqv h1', grow_eqv hkm1, grow_eqv hk1,
        grow_eqv hk2, grow_eqv h2', hev_pick, hm_drop, hfex, hf] with
        w e1 ekm ek1 ek2 e2 hp' hmi hfe hfw
      change m3 (Reidx.grow hk2 (ShelfModel.trim km w)) ∈ q0 (Reidx.grow hk1 (ShelfModel.trim km w)) at hmi
      change m3 (Reidx.grow hk2 (ShelfModel.trim km w)) (f3 (Reidx.grow hk2 (ShelfModel.trim km w))) at hfe
      change m3 (Reidx.grow h2' (ShelfModel.trim km' w)) (f4 (Reidx.grow hkm2 (ShelfModel.trim km' w))) at hfw
      change ∀ m ∈ q0 (ShelfModel.trim j w), (∃ f, m f) → _ at hp'
      have eq_k1 : Reidx.grow hk1 (Reidx.grow hkm1 (ShelfModel.trim km' w)) = ShelfModel.trim j w := by
        rw [ekm]; exact ek1
      have eq_k2 : Reidx.grow hk2 (Reidx.grow hkm1 (ShelfModel.trim km' w)) =
          Reidx.grow hk2 (ShelfModel.trim km w) := by rw [ekm]
      have eq_m : m3 (Reidx.grow hk2 (ShelfModel.trim km w)) = m3 (Reidx.grow h2' (ShelfModel.trim km' w)) := by
        rw [ek2, e2]
      rw [ek1] at hmi
      rw [e1, eq_k1, eq_k2]
      exact (hp' _ hmi ⟨_, hfe⟩).2 _ (eq_m.symm ▸ hfw)

/-- Unconditional verbatim `NSA.Oracle.Ready`! -/
theorem oracle_ready : Oracle.Ready :=
  let ⟨t⟩ := first
  ⟨t.observer, t.spec⟩

end Conjectures.Bsd.OraclePlateProof.Run

end O06cOracleReady
-- ===== end Conjectures.Bsd.OraclePlateProof.O06cOracleReady =====
