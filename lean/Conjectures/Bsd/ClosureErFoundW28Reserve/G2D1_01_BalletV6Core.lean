import Conjectures.Bsd.ClosureExportErUpperMegaA.M08Ballet
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.BalletV4

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

-- Source module: BalletV6Audit
/- Negative tests on the original signatures only. No performance result
   depends on these tests. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Legacy
open ErUpperMegaA ErUpperMegaA.NSA ErUpperMegaA.Square
open ErUpperMegaA.Growth ErUpperMegaA.Ballet

variable {G : Scale} {κ κH : HX.Sig G} {V : HX.SpaceObj G κ}
    {d : Recipe} {q : Strip} {ε : HReal} {z : G.R} {K : ℝ}

/-- On a space with an isometric action the unrestricted run premise would
    force every possible vote to lie at infinitesimal distance from the base.
    No change of flag space, distance, gate or automorphism is used. -/
theorem vote_bound (runs : RunTheorem) (p : Play d q ε V)
    (fit : Fit p z K) (self : ∀ X, (V.nd X X).val = 0)
    (nn : ∀ X Y, 0 ≤ (V.nd X Y).val)
    (iso : ∀ g X Y, (V.nd (V.moveAut g X) (V.moveAut g Y)).val = (V.nd X Y).val)
    (r : d.RunIdx) (W : V.Flag) (gw : p.Gate (r.val + 1) W)
    (U : V.Flag) (e : ℝ) (he : 0 < e) : (V.nd p.y.base U).val ≤ std e := by
  let b : Play d q ε V := { p with vote := fun _ => U }
  have pack : b.Packs z := ⟨fit.pack.box, fit.pack.y_zero, fit.pack.x_zero,
    fit.pack.y_trace, fit.pack.x_trace, fit.pack.y_neutral, fit.pack.x_neutral, fit.pack.z_pos⟩
  have angle : b.Angle K := ⟨fit.angle.line, fit.angle.tail, fit.angle.lipschitz, fit.angle.switch⟩
  have gate : b.Gate (r.val + 1) W := ⟨gw.box, gw.nonneg_npair, gw.size_bound⟩
  obtain ⟨S, run⟩ := runs b (z := z) (K := K)
    ⟨fit.small, fit.large, fit.wide, pack, angle, fit.one⟩
  let A := V.moveAut (p.M (r.val + 1)) p.y.base
  let B := V.moveAut (p.M 0) (S r.val)
  let X := HX.prodFlag (V := V) A B
  have start : Span (HX.prodObj V V) X X 0 := by
    change (V.nd A A).val + (V.nd B B).val ≤ 0
    rw [self, self, add_zero]
  obtain ⟨Y, hy, sp⟩ := run.approach r W gate (fun _ Y => Y = X)
    ⟨X, rfl, start⟩ (fun _ _ _ _ h => h) e he
  change Y = X at hy
  rw [hy] at sp
  change (V.nd (V.moveAut (p.M (r.val+1)) p.y.base) (V.moveAut (p.M (r.val+1)) U)).val +
    (V.nd B (V.moveAut (p.M 0) (S (r.val+1)))).val ≤ std e at sp
  rw [iso] at sp
  exact le_trans (le_add_of_nonneg_right (nn _ _)) sp

/-- A single resolved direction at one legal gate rules out the legacy premise. -/
theorem no_run_of_separation (p : Play d q ε V) (fit : Fit p z K)
    (self : ∀ X, (V.nd X X).val = 0) (nn : ∀ X Y, 0 ≤ (V.nd X Y).val)
    (iso : ∀ g X Y, (V.nd (V.moveAut g X) (V.moveAut g Y)).val = (V.nd X Y).val)
    (r : d.RunIdx) (W : V.Flag) (gw : p.Gate (r.val + 1) W)
    (U : V.Flag) (e : ℝ) (he : 0 < e) (sep : std e < (V.nd p.y.base U).val) :
    ¬ RunTheorem :=
  fun runs => not_le_of_gt sep (vote_bound runs p fit self nn iso r W gw U e he)

variable {C : Curve G κ κH} {V' : HPrime → HX.SpaceObj G κH}

/-- Only the unconstrained loss schedule changes. All plays, gates, spin
    estimates and even the particular realized run survive that change. -/
theorem loss_obstruction (p : Play d q ε V) (a : C.Bundle V V') {m : ℝ} (hm : 0 < m)
    (fit : Fit p z K) (quota : p.Quota a K) (S : ℕ → V.Flag) (run : p.Run K S)
    (F : d.Reg → V.Flag) (fits : ∀ r, V.fits (F r) C.RoofH)
    (close : ∀ r, Much 2 (V.nd (F r) (p.center r)).val 1)
    (fees : ∀ X, 0 ≤ fee a ε X) (B : ℝ) (hB : 0 ≤ B)
    (bound : (∑ r : d.Reg, cost a ε m (F r) (p.ante r)) ≤ std B) :
    ∃ (q' : Strip) (p' : Play d q' ε V), Fit p' z K ∧ p'.Quota a K ∧
      p'.Run K S ∧ ∀ L : ℝ, 1 ≤ L → ¬ p'.Perform a m L := by
  let q' : Strip := { q with loss := fun _ => -(B + 1) }
  let b : Play d q' ε V := ⟨p.P, p.y, p.x, p.M, p.vote⟩
  have pack : b.Packs z := ⟨fit.pack.box, fit.pack.y_zero, fit.pack.x_zero,
    fit.pack.y_trace, fit.pack.x_trace, fit.pack.y_neutral, fit.pack.x_neutral, fit.pack.z_pos⟩
  have angle : b.Angle K := ⟨fit.angle.line, fit.angle.tail, fit.angle.lipschitz, fit.angle.switch⟩
  refine ⟨q', b, ⟨fit.small, fit.large, fit.wide, pack, angle, fit.one⟩,
    ⟨?_, quota.ramp, quota.jitter⟩, ⟨run.zero, run.approx, ?_⟩, ?_⟩
  · intro j hj hn
    obtain ⟨R, hr, costR⟩ := quota.gate j hj hn
    exact ⟨R, ⟨hr.box, hr.nonneg_npair, hr.size_bound⟩, costR⟩
  · intro r W gate
    exact run.approach r W ⟨gate.box, gate.nonneg_npair, gate.size_bound⟩
  · intro L hL perf
    obtain ⟨T, _, _, total⟩ := perf F fits close
    have nn : 0 ≤ ∑ r : d.Reg, cost a ε m (T r) (b.post r) := by
      apply Finset.sum_nonneg
      intro r _
      have m0 : (0 : HReal) ≤ std (m / 2) :=
        Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ => half_pos hm |>.le)
      exact add_nonneg (fees _) (mul_nonneg m0 (sq_nonneg _))
    rw [Finset.sum_sub_distrib] at total
    have lb := sub_le_sub nn bound
    rw [zero_sub] at lb
    have low : -(std B : HReal) ≤ std (L * -(B + 1)) := lb.trans total
    change -Scale.stdRingHom B ≤ Scale.stdRingHom (L * -(B + 1)) at low
    rw [← map_neg] at low
    have absurdBound : -B ≤ L * -(B + 1) := (Filter.Germ.coe_le.mp low).exists.choose_spec
    nlinarith

/-- On any admissible input of bounded total cost with nonnegative fees,
    the old implication itself forces its premise to be empty. Only the
    loss changes in the test. This is a negative result, independent of V6. -/
theorem implication_forces_no_run (p : Play d q ε V) (a : C.Bundle V V')
    {m : ℝ} (hm : 0 < m) (fl : Floor C V ε) (fit : Fit p z K)
    (quota : p.Quota a K) (F : d.Reg → V.Flag) (fits : ∀ r, V.fits (F r) C.RoofH)
    (close : ∀ r, Much 2 (V.nd (F r) (p.center r)).val 1)
    (fees : ∀ X, 0 ≤ fee a ε X) (B : ℝ) (hB : 0 ≤ B)
    (bound : (∑ r : d.Reg, cost a ε m (F r) (p.ante r)) ≤ std B)
    (implication : RunTheorem → Ballet.Theorem) : ¬ RunTheorem := by
  intro runs
  obtain ⟨S, run⟩ := runs p fit
  obtain ⟨q', b, good, paid, _, impossible⟩ :=
    loss_obstruction p a hm fit quota S run F fits close fees B hB bound
  obtain ⟨L, hL, uniform⟩ := implication runs m hm K fit.one
  exact impossible L hL (uniform b a fl good.pack good.angle paid)

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Legacy

-- Source module: BalletV6Track
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA PatchUpperBalletAirV4.BalletV4

variable {G : Scale} {κ : ErUpperMegaA.HX.Sig G} {d : RecipeV4}
    {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}

/-- Sample the actual spin at each prescribed phase. -/
def track (p : PlayV4 d q ε V) (k : ℕ) : V.Flag :=
  p.Y (std (phiV4 d k))

theorem track_zero (p : PlayV4 d q ε V) {z : G.R} (hp : p.Packs z) :
    track p 0 = p.y.base := by
  have phase : phiV4 d 0 = 0 := by simp [phiV4]
  unfold track PlayV4.Y
  rw [phase]
  change p.y.run (fun _ => tempoV4 d ε * 0) = p.y.base
  simp only [mul_zero, hp.y_zero]

theorem track_exact (p : PlayV4 d q ε V) (k : ℕ) :
    SpanV4 V (track p k) (p.Y (std (phiV4 d k))) 0 :=
  (V.nd_self _).le

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Interface
/-
Copyright (c) 2026 Contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Isolated interface declarations from BalletV5Ifaces.lean, mirror
94bbc98d65f606d9dbf95f7948a7b89aea989814. Based on openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2. The declarations below are
unchanged. Only the dependency list and introductory comment differ.
-/


namespace Conjectures.Bsd.ClosureErArithmeticRoot.ArBalletV5

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq
open Conjectures.Bsd.PatchUpperBalletAirV4.NSA
open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

/-- Strengthened `SpaceObjV5`: extends `SpaceObjV4` with genuine midpoint and
translation-contractivity laws (`segFlag` cannot ignore its second argument). -/
structure SpaceObjV5 (G : Scale) (κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G)
    extends SpaceObjV4 G κ where
  addFlag_nd_le : ∀ X Y Z : Flag, (nd (addFlag X Z) (addFlag Y Z)).val ≤ (nd X Y).val
  segFlag_zero : ∀ X Y : Flag, segFlag X Y 0 = X
  segFlag_one : ∀ X Y : Flag, segFlag X Y 1 = Y
  segFlag_nd_left : ∀ (X Y : Flag) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (nd X (segFlag X Y (std t))).val ≤ std t * (nd X Y).val
  segFlag_nd_right : ∀ (X Y : Flag) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (nd (segFlag X Y (std t)) Y).val ≤ std (1 - t) * (nd X Y).val
  segFlag_midpoint : ∀ X Y : Flag,
    (nd (segFlag X Y (std (1 / 2 : ℝ))) X).val =
      (nd (segFlag X Y (std (1 / 2 : ℝ))) Y).val

/-- Product space object preserving all `SpaceObjV5` midpoint/metric laws. -/
def prodObjV5 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V W : SpaceObjV5 G κ) : SpaceObjV5 G κ where
  toSpaceObjV4 := prodObjV4 V.toSpaceObjV4 W.toSpaceObjV4
  addFlag_nd_le X Y Z :=
    show (V.nd (V.addFlag X.1 Z.1) (V.addFlag Y.1 Z.1)).val +
        (W.nd (W.addFlag X.2 Z.2) (W.addFlag Y.2 Z.2)).val ≤
        (V.nd X.1 Y.1).val + (W.nd X.2 Y.2).val from
      (add_le_add (V.addFlag_nd_le X.1 Y.1 Z.1) (W.addFlag_nd_le X.2 Y.2 Z.2))
  segFlag_zero X Y := Prod.ext (V.segFlag_zero X.1 Y.1) (W.segFlag_zero X.2 Y.2)
  segFlag_one X Y := Prod.ext (V.segFlag_one X.1 Y.1) (W.segFlag_one X.2 Y.2)
  segFlag_nd_left X Y t h0 h1 := by
    change (V.nd X.1 (V.segFlag X.1 Y.1 (std t))).val +
        (W.nd X.2 (W.segFlag X.2 Y.2 (std t))).val ≤
        std t * ((V.nd X.1 Y.1).val + (W.nd X.2 Y.2).val)
    rw [mul_add]
    exact add_le_add (V.segFlag_nd_left X.1 Y.1 t h0 h1) (W.segFlag_nd_left X.2 Y.2 t h0 h1)
  segFlag_nd_right X Y t h0 h1 := by
    change (V.nd (V.segFlag X.1 Y.1 (std t)) Y.1).val +
        (W.nd (W.segFlag X.2 Y.2 (std t)) Y.2).val ≤
        std (1 - t) * ((V.nd X.1 Y.1).val + (W.nd X.2 Y.2).val)
    rw [mul_add]
    exact add_le_add (V.segFlag_nd_right X.1 Y.1 t h0 h1) (W.segFlag_nd_right X.2 Y.2 t h0 h1)
  segFlag_midpoint X Y := by
    change (V.nd (V.segFlag X.1 Y.1 (std (1 / 2 : ℝ))) X.1).val +
        (W.nd (W.segFlag X.2 Y.2 (std (1 / 2 : ℝ))) X.2).val =
        (V.nd (V.segFlag X.1 Y.1 (std (1 / 2 : ℝ))) Y.1).val +
        (W.nd (W.segFlag X.2 Y.2 (std (1 / 2 : ℝ))) Y.2).val
    rw [V.segFlag_midpoint, W.segFlag_midpoint]

/-- Pinned upstream Ballet play constructors (`Seams.lean:61-62`, `Kick.lean:32-48`,
`Run.lean:56`) preventing the unconstrained `vote` / `shake` / `dip` / `rampAmt`
counterexample from `Refutea5d4961b2fce79bc39889ead`. -/
structure PlayV5 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (d : RecipeV4) (q : StripV4) (ε : HReal) (V : SpaceObjV5 G κ) where
  raw : PlayV4 d q ε V.toSpaceObjV4
  duet : ℕ → (Fin 2 → V.Flag) → (prodObjV5 V V).Flag
  line : ℝ → ℝ → V.Flag
  constFlag : HReal → V.Flag
  bump : ℝ → ℝ → ℝ → Fin 2 → ℝ
  stepFlag : ℝ → ℝ → ℝ → V.Flag
  poseFlag : ℕ → ℝ → DirV4 → V.Flag → Fin 2 → V.Flag
  voteFn : ℕ → V.Flag → ((HNat → HReal) → V.Flag) → V.Flag → V.Flag
  rampAmtFn : ℕ → ℝ
  -- Exact upstream field pins (Seams.lean:61-62, Kick.lean:32-48, Run.lean:56)
  vote_pin : ∀ j : ℕ, raw.vote j = voteFn j raw.y.base raw.y.run raw.P
  shake_pin : ∀ (j : ℕ) (s : ℝ), raw.shake j s = duet j (fun _ => line 0 s)
  dip_pin : ∀ (j : ℕ) (s t h : ℝ),
    raw.dip j s t h = duet j (fun i => constFlag (std (deltaV4 q d * bump s t h i)))
  rampAmt_pin : ∀ r : RunIdxV4 d, raw.rampAmt r = rampAmtFn r.val
  -- Vote / goal coherence: a vote stays within the reachable tick-approach ball
  -- of the round opening/ending (eliminates disconnected `vote := true` exploits).
  vote_coherent : ∀ (r : RunIdxV4 d) (W : (prodObjV5 V V).Flag)
    (S : ℕ → V.Flag) (e : ℝ), 0 < e →
    raw.Gate (r.val + 1) W →
    ∀ (reach : ℝ → (prodObjV5 V V).Flag → Prop),
      (∃ X, reach 0 X ∧ SpanV4 (prodObjV4 V.toSpaceObjV4 V.toSpaceObjV4) X (openingV4 raw S r) 0) →
      (∀ t u, t ≤ u → ∀ X, reach t X → reach u X) →
      (∀ t h, 0 ≤ t → 0 < h → t + h ≤ q.C →
        ∀ X, reach t X → reach (t + h) (raw.tick r W t h X)) →
      ∃ X, reach q.C X ∧ SpanV4 (prodObjV4 V.toSpaceObjV4 V.toSpaceObjV4) X (endingV4 raw S r) e

/-- Faithful repaired public task 1 (`L-bsd-upper-cs-ballet-run-v5`, 95 pt):
replaces refuted `CsBalletRunV4` with pinned `PlayV5` over CAT(0) midpoint `SpaceObjV5`. -/
def CsBalletRunV5 : Prop :=
  ∀ {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV5 G κ}
    (p : PlayV5 d q ε V) {z : G.R} {K : ℝ},
    FitV4 p.raw z K →
    (∀ k : ℕ, k ≤ d.N →
      (V.nd p.raw.y.base (p.raw.Y (std (phiV4 d k)))).val ≤ std (20 * roomV4 d q K)) →
    ∃ S : ℕ → V.Flag, RunV4 p.raw K S

end Conjectures.Bsd.ClosureErArithmeticRoot.ArBalletV5

-- Source module: BalletV6Run
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA PatchUpperBalletAirV4.BalletV4 ClosureErArithmeticRoot.ArBalletV5

variable {G : Scale} {κ : ErUpperMegaA.HX.Sig G} {d : RecipeV4}
    {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}

theorem std_le {a b : ℝ} (h : a ≤ b) : std a ≤ std b :=
  Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ => h)

theorem room_pos (d : RecipeV4) (q : StripV4) {K : ℝ} (hK : 1 ≤ K) :
    0 < roomV4 d q K := by
  have hn : 0 < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts
  have hc := q.clip
  have hs := q.s_pos
  have hk := zero_lt_one.trans_le hK
  unfold roomV4 deltaV4 OAI.NumberTheory.RankCircuits.Assembly.Strip.tail
  positivity

/-- Finite trajectories generated by the prescribed midpoint ticks and waiting. -/
inductive Walk (p : PlayV4 d q ε V) (S : ℕ → V.Flag) (r : RunIdxV4 d)
    (W : (prodObjV4 V V).Flag) : ℝ → (prodObjV4 V V).Flag → Prop where
  | start : Walk p S r W 0 (openingV4 p S r)
  | idle {t u X} : t ≤ u → Walk p S r W t X → Walk p S r W u X
  | tick {t h X} : 0 ≤ t → 0 < h → t + h ≤ q.C →
      Walk p S r W t X → Walk p S r W (t + h) (p.tick r W t h X)

theorem Walk.realize {p : PlayV4 d q ε V} {S : ℕ → V.Flag} {r : RunIdxV4 d}
    {W X : (prodObjV4 V V).Flag} {t : ℝ} (h : Walk p S r W t X)
    (reach : ℝ → (prodObjV4 V V).Flag → Prop)
    (start : ∃ Y, reach 0 Y ∧ SpanV4 (prodObjV4 V V) Y (openingV4 p S r) 0)
    (idle : ∀ a b, a ≤ b → ∀ Y, reach a Y → reach b Y)
    (step : ∀ a b, 0 ≤ a → 0 < b → a + b ≤ q.C →
      ∀ Y, reach a Y → reach (a + b) (p.tick r W a b Y)) :
    reach t X := by
  induction h with
  | start =>
    obtain ⟨Y, hy, hs⟩ := start
    have eq := (prodObjV4 V V).nd_eq_zero Y (openingV4 p S r)
      (le_antisymm hs ((prodObjV4 V V).nd_nonneg _ _))
    exact eq ▸ hy
  | idle hab _ ih => exact idle _ _ hab _ ih
  | tick ha hb hc _ ih => exact step _ _ ha hb hc _ ih

/-- An arbitrary reach predicate can be tested against finite trajectories. -/
def Tracks (p : PlayV4 d q ε V) (S : ℕ → V.Flag) : Prop :=
  ∀ (r : RunIdxV4 d) (W : (prodObjV4 V V).Flag), p.Gate (r.val + 1) W →
    ∀ e : ℝ, 0 < e → ∃ X, Walk p S r W q.C X ∧
      SpanV4 (prodObjV4 V V) X (endingV4 p S r) e

theorem run_track (p : PlayV4 d q ε V) {z : G.R} {K : ℝ} (fit : FitV4 p z K)
    (path : Tracks p (track p)) : RunV4 p K (track p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [track_zero p fit.pack]
    exact (V.nd_self _).le
  · intro k _
    have hr := room_pos d q fit.one
    exact (track_exact p k).trans (std_le (by positivity))
  · intro r W gate reach start idle step e he
    obtain ⟨X, hX, close⟩ := path r W gate e he
    exact ⟨X, hX.realize reach start idle step, close⟩

/-- On the pinned interface, specialize the coherence law only to actual finite walks. -/
theorem pinned_walk {U : SpaceObjV5 G κ} (p : PlayV5 d q ε U) :
    Tracks p.raw (track p.raw) := by
  intro r W gate e he
  exact p.vote_coherent r W (track p.raw) e he gate (Walk p.raw (track p.raw) r W)
    ⟨_, .start, ((prodObjV4 U.toSpaceObjV4 U.toSpaceObjV4).nd_self _).le⟩
    (fun _ _ le _ h => .idle le h)
    (fun _ _ ha hb hc _ h => .tick ha hb hc h)

theorem pinned_run {U : SpaceObjV5 G κ} (p : PlayV5 d q ε U)
    {z : G.R} {K : ℝ} (fit : FitV4 p.raw z K) :
    RunV4 p.raw K (track p.raw) :=
  run_track p.raw fit (pinned_walk p)

theorem track_moves (p : PlayV4 d q ε V) {z : G.R} (hp : p.Packs z) {k : ℕ}
    (h : p.Y (std (phiV4 d k)) ≠ p.y.base) : track p k ≠ track p 0 := by
  rw [track_zero p hp]
  exact h

/-- Same public proposition. The base-to-phase estimate is unnecessary. -/
theorem csBalletRunV6 : CsBalletRunV5 := by
  intro G κ d q ε U p z K fit _
  exact ⟨track p.raw, pinned_run p fit⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Floor
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA ErUpperMegaA.Growth PatchUpperBalletAirV4.BalletV4
open PatchUpperBalletAirV4.NSA

variable {G : Scale} {κ κH : ErUpperMegaA.HX.Sig G}
    {V : SpaceObjV4 G κ} {C : CurveV4 G κ κH} {ε : HReal}

/-- The second power already forces a quarter-unit bound. -/
theorem much_quarter {g x : HReal} (h : Much g x 1) : |x| < 1 / 4 := by
  have hlt : max 2 |g| ^ 2 * |x| < |(1 : HReal)| := lt_of_not_ge (fun hle => h ⟨2, hle⟩)
  have hsq : (2 : HReal) ^ 2 ≤ max 2 |g| ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
  have est := (mul_le_mul_of_nonneg_right hsq (abs_nonneg x)).trans_lt hlt
  rw [abs_one] at est
  linarith

theorem residue_small {x : HReal} (hx : x ≤ 1 / 2) : (resV4 G x).val ≤ 3 / 4 := by
  have estimate (h : ∃ z ∈ G.coefficient, AlmostEq G.v x z) : h.choose ≤ 3 / 4 := by
    have bound := much_quarter h.choose_spec.2
    linarith [(abs_lt.mp bound).1]
  unfold resV4 Scale.R.val Scale.R
  split
  · generalize_proofs
    apply estimate
  · change (0 : HReal) ≤ 3 / 4
    norm_num

/-- The width required by the run follows from the ambient inverse dimension
    inequality. No additional width hypothesis is needed at performance time. -/
theorem floor_wide (fl : FloorV4 C V ε) : (resV4 G G.v⁻¹).val ≤ V.dim.val := by
  have hv : (2 : HReal) ≤ G.v := by
    unfold Scale.v
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hi : G.v⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hv
  have bound := much_quarter fl.inv_dim
  have h := lt_of_le_of_lt (le_max_left _ _) (abs_lt.mp bound).2
  exact (residue_small (G := G) hi).trans (by linarith)

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
