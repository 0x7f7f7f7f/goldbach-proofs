import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC04FixedDefs
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0bSpec
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC04ViaComplete
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse02

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Coarse arena module 03/06: concatenation of the rebuild chain parts
   FR08cIdentify, FR06bOpClear, FR04cChargeCore, FR01dOpPowers, FR03bFsFlow, FR01eOpExtras. -/

section FR08cIdentify

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/Identify.lean`).

Identification of constrained sections (`degree_hi`, `len_match`, `common`,
`common_le`, `common_len`, `common_dist`, `common_sol`, `identify`, `value`,
`degree_le`, `hit`) anchored directly on `ShaOpsSweetspotV2.PackFull`.
Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PackIdentify

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.FsRebuildFixed.PackGrade
open Conjectures.Bsd.FsRebuildFixed.PackImage

section Identify

variable {D : Script} [TapeTheoryFull] {P : PackFull D} {S : SquareFull D}
  (I : Image P S) {X : P.Cuts} {B : P.Hist} {m : Move D.K P.Cuts}

private theorem histWtCost_instCut (B : P.Hist) (g : P.Cuts → S.tape.Cut) :
    scHistCost S.tape (B.instCut g) = histWtCost B := by
  unfold scHistCost histWtCost moveWtCost History.instCut
  simp [List.map_map, Function.comp_def]

private theorem pack_valid_tail (k : P.Valid (m :: B)) : P.Valid B :=
  ⟨fun x hx => k.active x (List.mem_cons_of_mem m hx),
   fun x hx => k.bounded x (List.mem_cons_of_mem m hx)⟩

private theorem pack_valid_head (k : P.Valid (m :: B)) : P.Bounded m.X :=
  k.bounded m (List.mem_cons_self ..)

theorem degree_hi (k : P.Valid B) :
    S.tape.deg (B.instCut (lift I)) ⊤ = degree P B P.hi := by
  induction B with
  | nil =>
    change S.tape.deg [] ⊤ = degree P [] P.hi
    rw [degree_nil_hi P]
    have htop : S.tape.Opt [] 0 ⊤ := by
      simpa [scHistCost] using tape_opt_top S.tape S.tape_valid []
    have heq := htop.2
    rw [zero_mul, add_zero, S.tape_valid.sol_nil] at heq
    exact heq.trans (sq_zero_len_V le_rfl ⊤)
  | cons m B ih =>
    have htail := pack_valid_tail k
    have hhead := pack_valid_head k
    have hadm : S.tape.Adm (lift I m.X) := subset_closure (small I hhead)
    change S.tape.deg ({ v := m.v, d := m.d, nonneg := m.nonneg, X := lift I m.X } :: History.instCut (lift I) B) ⊤ = _
    rw [tape_deg_cons_top S.tape S.tape_valid hadm, ih htail,
      degree_cons_hi (bounded_good hhead), len_lift I (bounded_good hhead)]
    rfl

theorem len_match (k : P.Valid B) :
    ∀ᶠ w in atTop, len (S.tape.sol (B.instCut (lift I)) w) = len (I.sect B P.hi w) := by
  filter_upwards [eventually_gt_atTop (histWtCost B)] with w hw
  rw [I.count k (bounded_hi P) w, valid_count_hi k hw,
    tape_len_sol S.tape S.tape_valid _ (by rw [histWtCost_instCut]; exact hw.le),
    degree_hi I k]

def common (B : P.Hist) (m : Move D.K P.Cuts) (f : D.R) : S.Sections :=
  fun w => (S.send f (w - moveWtCost m) w).map (I.sect B P.hi (w - moveWtCost m)) ⊔ I.sect B m.X w

variable {f : D.R}

theorem common_le (k : P.Valid (m :: B))
    (hf : Op.Good D.n f) (hs : OpScalar f) (hne : f ≠ 0)
    (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) (hc : Op.cost D.n f ≤ moveWtCost m) :
    common I B m f ≤ I.sect (m :: B) P.hi :=
  fun w => sup_le (I.clear k hf hs hne hdiv hc w) (I.anchor k w)

theorem common_len (k : P.Valid (m :: B))
    (hf : Op.Good D.n f) (hs : OpScalar f) (hne : f ≠ 0)
    (hc : Op.cost D.n f ≤ moveWtCost m) (w : ℝ) :
    len (common I B m f w) =
      count P B P.hi (w - moveWtCost m) + count P B m.X w - count P B m.X (w - moveWtCost m) := by
  have g := Hom.len_grade (S.send f (w - moveWtCost m) w)
    (I.sect B P.hi (w - moveWtCost m)) (I.sect B m.X w)
  have hw : w - moveWtCost m + Op.cost D.n f ≤ w :=
    (add_le_add_right hc _).trans_eq (sub_add_cancel w (moveWtCost m))
  rw [I.reflect (pack_valid_tail k) (pack_valid_head k) hf hs hne hw,
    I.count (pack_valid_tail k) (pack_valid_head k) (w - moveWtCost m),
    I.count (pack_valid_tail k) (bounded_hi P),
    I.count (pack_valid_tail k) (pack_valid_head k)] at g
  exact eq_sub_of_add_eq' g

theorem common_dist (k : P.Valid (m :: B))
    (hf : Op.Good D.n f) (hs : OpScalar f) (hne : f ≠ 0)
    (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) (hc : Op.cost D.n f ≤ moveWtCost m) :
    Tendsto (fun w => dist (common I B m f w) (I.sect (m :: B) P.hi w)) atTop (𝓝 0) := by
  have ht : Tendsto (fun w => w - moveWtCost m) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨r, hr⟩ := valid_asymptote (pack_valid_tail k) (pack_valid_head k)
  have h := (hr.comp ht).sub hr
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (histWtCost (m :: B)),
    ht.eventually (eventually_gt_atTop (histWtCost B))] with w h₁ h₂
  rw [dist_rank_of_le (common_le I k hf hs hne hdiv hc w),
    I.count k (bounded_hi P), common_len I k hf hs hne hc,
    valid_count_hi k h₁, valid_count_hi (pack_valid_tail k) h₂,
    degree_cons_hi (bounded_good (pack_valid_head k))]
  simp only [Function.comp_apply]
  ring

private theorem le_sec_aux (k : P.Valid B) (hx : P.Bounded X)
    (eq : I.sect B P.hi = S.tape.sol (B.instCut (lift I))) :
    I.sect B X ≤ S.tape.sec (B.instCut (lift I)) (lift I X) :=
  fun w => le_inf (((I.inside k hx).trans_eq eq) w) (le_sat I k hx w)

private theorem sol_shift_aux {B' : S.tape.Hist} {m' : Move D.K S.tape.Cut}
    {f : D.R} (hf : Op.Good D.n f) (hs : OpScalar f)
    (hdiv : Op.DivAt D.n (VPlaceRep m'.v.2) m'.d f)
    {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    (S.send f v w).map (S.tape.sol B' v) ≤ S.tape.sol (m' :: B') w :=
  S.tape_valid.sol_shift m' B' hf hs hdiv hw

private theorem sol_cons_aux {B' : S.tape.Hist} {m' : Move D.K S.tape.Cut}
    (hm : S.tape.Small m'.X) (w : ℝ) :
    S.tape.sec B' m'.X w ≤ S.tape.sol (m' :: B') w :=
  S.tape_valid.sol_cons hm B' w

theorem common_sol (k : P.Valid (m :: B))
    (hf : Op.Good D.n f) (hs : OpScalar f)
    (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) (hc : Op.cost D.n f ≤ moveWtCost m)
    (eq : I.sect B P.hi = S.tape.sol (History.instCut (lift I) B)) :
    common I B m f ≤ S.tape.sol (History.instCut (lift I) (m :: B)) := by
  intro w
  have hw' : w - moveWtCost m + Op.cost D.n f ≤ w :=
    (add_le_add_right hc (w - moveWtCost m)).trans_eq (sub_add_cancel w (moveWtCost m))
  have h1 : (S.send f (w - moveWtCost m) w).map (I.sect B P.hi (w - moveWtCost m)) ≤
      S.tape.sol (History.instCut (lift I) (m :: B)) w := by
    rw [congrFun eq (w - moveWtCost m)]
    exact sol_shift_aux (B' := History.instCut (lift I) B)
      (m' := { v := m.v, d := m.d, nonneg := m.nonneg, X := lift I m.X }) hf hs hdiv hw'
  have h2 : I.sect B m.X w ≤ S.tape.sol (History.instCut (lift I) (m :: B)) w :=
    (le_sec_aux I (pack_valid_tail k) (pack_valid_head k) eq w).trans
      (sol_cons_aux (B' := History.instCut (lift I) B)
        (m' := { v := m.v, d := m.d, nonneg := m.nonneg, X := lift I m.X })
        (small I (pack_valid_head k)) w)
  exact sup_le h1 h2

/-- Identification of solutions for histories of bounded cuts (parameterized by clearing op existence). -/
theorem identify_of_clears
    (hex : ∀ (v : AllVPlace D.K) {d : ℝ}, 0 ≤ d →
      ∃ f : D.R, Op.Good D.n f ∧ OpScalar f ∧ f ≠ 0 ∧
        Op.DivAt D.n (VPlaceRep v.2) d f ∧ Op.cost D.n f ≤ VPlaceWeight v.2 * d)
    (k : P.Valid B) :
    I.sect B P.hi = S.tape.sol (B.instCut (lift I)) := by
  induction B with
  | nil =>
    change I.sect [] P.hi = S.tape.sol []
    rw [S.tape_valid.sol_nil]
    funext w
    apply eq_of_len_eq le_top
    rw [I.count k (bounded_hi P), count_nil P w]
    exact (S.V_vol w).symm
  | cons m B ih =>
    obtain ⟨f, hf, hs, hne, hdiv, hc⟩ := hex m.v m.nonneg
    have hle := common_sol I k hf hs hdiv hc (ih (pack_valid_tail k))
    funext w
    refine tendsto_nhds_unique
      (tape_prefix_tendsto_comap (I.closed k) (common_dist I k hf hs hne hdiv hc) w)
      (tape_prefix_tendsto_comap (S.tape_valid.prefixClosed_sol _)
        ((common_dist I k hf hs hne hdiv hc).congr' ?_) w)
    filter_upwards [len_match I k] with v hv
    rw [dist_rank_of_le (common_le I k hf hs hne hdiv hc v), dist_rank_of_le (hle v), hv]

theorem value_of_identify (k : P.Valid B)
    (hid : I.sect B P.hi = S.tape.sol (B.instCut (lift I))) (w : ℝ) :
    len (S.tape.sol (B.instCut (lift I)) w) = count P B P.hi w := by
  rw [← hid, I.count k (bounded_hi P)]

theorem degree_le_of_identify (k : P.Valid B) (hx : P.Bounded X)
    (hid : I.sect B P.hi = S.tape.sol (B.instCut (lift I))) :
    degree P B X ≤ S.tape.deg (B.instCut (lift I)) (lift I X) := by
  apply ge_of_tendsto (S.tape_valid.sec_growth _ (small I hx))
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [le_sub_iff_add_le, len_lift I (bounded_good hx)]
  apply le_trans _ (len_mono (le_sec_aux I k hx hid w))
  have hl := valid_lower k hx w
  rw [max_eq_left hw] at hl
  rw [I.count k hx w]
  exact hl

theorem hit_of_identify (k : P.Valid B)
    (hid : I.sect B P.hi = S.tape.sol (B.instCut (lift I))) {w : ℝ} (hw : 0 ≤ w) :
    ∃ X, P.Bounded X ∧ S.tape.Opt (B.instCut (lift I)) w (lift I X) ∧
      I.sect B X w = S.tape.sol (B.instCut (lift I)) w := by
  obtain ⟨X, hx, score, cnt⟩ := valid_hit k hw
  refine ⟨X, hx, ⟨small I hx, ?_⟩, ?_⟩
  · apply (tape_le_len_sol S.tape S.tape_valid _ (small I hx) _).antisymm
    rw [value_of_identify I k hid, score, len_lift I (bounded_good hx)]
    exact add_le_add (degree_le_of_identify I k hx hid) le_rfl
  · rw [← hid]
    apply eq_of_len_eq (I.inside k hx w)
    rw [I.count k hx, I.count k (bounded_hi P), cnt]

end Identify

end Conjectures.Bsd.FsRebuildFixed.PackIdentify

end

end FR08cIdentify

section FR06bOpClear

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/{Tape/Bridge.lean, Rebuild/Identify.lean}`).

Clean `exists_clears` (via `ShowCurtain.OpCrt.op_small_scalar`, zero `ShowTheory`),
plus unconditional `identify`, `value`, `degree_le`, `hit`. Zero `p283`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpClear

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.PackImage
open Conjectures.Bsd.FsRebuildFixed.PackIdentify

theorem exists_clears_fixed (D : Script) (v : AllVPlace D.K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ f : D.R, Op.Good D.n f ∧ OpScalar f ∧ f ≠ 0 ∧
      Op.DivAt D.n (VPlaceRep v.2) d f ∧ Op.cost D.n f ≤ VPlaceWeight v.2 * d := by
  obtain ⟨f, hne, hsc, hg, hc, hdiv⟩ :=
    op_small_scalar (S := D.S) (G := Gate) (n := D.n) (VPlaceRep v.2) hd
  rw [vplace_mk_rep] at hc
  exact ⟨f, hg, hsc, hne, hdiv, hc⟩

section UncondIdentify

variable {D : Script} [TapeTheoryFull] {P : PackFull D} {S : SquareFull D}
  (I : Image P S) {X : P.Cuts} {B : P.Hist}

theorem identify (k : P.Valid B) :
    I.sect B P.hi = S.tape.sol (B.instCut (lift I)) :=
  identify_of_clears I (fun v _ hd => exists_clears_fixed D v hd) k

theorem value (k : P.Valid B) (w : ℝ) :
    len (S.tape.sol (B.instCut (lift I)) w) = count P B P.hi w :=
  value_of_identify I k (identify I k) w

theorem degree_le (k : P.Valid B) (hx : P.Bounded X) :
    degree P B X ≤ S.tape.deg (B.instCut (lift I)) (lift I X) :=
  degree_le_of_identify I k hx (identify I k)

theorem hit (k : P.Valid B) {w : ℝ} (hw : 0 ≤ w) :
    ∃ X, P.Bounded X ∧ S.tape.Opt (B.instCut (lift I)) w (lift I X) ∧
      I.sect B X w = S.tape.sol (B.instCut (lift I)) w :=
  hit_of_identify I k (identify I k) hw

end UncondIdentify

end Conjectures.Bsd.FsRebuildFixed.OpClear

end

end FR06bOpClear

section FR04cChargeCore

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/{FoldSq,Fee}/{Charge,Guard,Adjust,Charged,Exact,ResCharge,Web,Suffix,Proportion,Good,Nonneg,Flat}.lean`).

Minimal collision-free charging, plate-adjust, exact-width, and cabinet-fee
layer reusing `ShaOpsAccessProof.V01a..V05g`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.ChargeCore

open Classical Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof

/-! ## 1. `boardShift` / `subPart` / `adjustFull` Helpers -/

section Helpers

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

theorem board_power_mul (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K) (x y : ℝ) :
    P.power u (x + y) = P.power u x * P.power u y := by
  unfold Board.power
  have hmul : scriptLift D (scriptPow D u.1 x) * scriptLift D (scriptPow D u.1 y) =
      scriptLift D (scriptPow D u.1 (x + y)) := by
    funext σ; change scriptPow D u.1 x * scriptPow D u.1 y = scriptPow D u.1 (x + y)
    exact (script_pow_add D u.1 x y).symm
  rw [← hmul]
  exact board_hot_mul P (script_bop_rat_pow D u.1 x) (script_bop_rat_pow D u.1 y)
    (script_bop_rat_pow_mul D u.1 x y) u

theorem board_power_zero (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K) :
    P.power u 0 = 1 := by
  unfold Board.power
  have hz : scriptLift D (scriptPow D u.1 0) = 1 := by
    funext σ; exact script_pow_zero D u.1
  rw [hz]
  exact board_hot_one P (script_bop_rat_one D) u

theorem board_power_iso (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K) (d : ℝ) :
    ∃ e : Tower.Iso (P.loc u) (P.loc u),
      e.hom = P.power u d ∧ e.inv = P.power u (-d) := by
  refine ⟨⟨P.power u d, P.power u (-d), ?_, ?_⟩, rfl, rfl⟩
  · intro x
    have h : P.power u (-d) * P.power u d = 1 := by
      rw [← board_power_mul, neg_add_cancel, board_power_zero]
    exact DFunLike.congr_fun h x
  · intro x
    have h : P.power u d * P.power u (-d) = 1 := by
      rw [← board_power_mul, add_neg_cancel, board_power_zero]
    exact DFunLike.congr_fun h x

theorem boardShift_eq_of_iso (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K)
    (d : ℝ) (L : (P.loc u).Lat) (e : Tower.Iso (P.loc u) (P.loc u))
    (h1 : e.hom = P.power u d) (h2 : e.inv = P.power u (-d)) :
    ShaOpsSweetspotV2.boardShift P u d L = e.lat L := by
  have hex : ∃ e' : Tower.Iso (P.loc u) (P.loc u),
      e'.hom = P.power u d ∧ e'.inv = P.power u (-d) := ⟨e, h1, h2⟩
  unfold ShaOpsSweetspotV2.boardShift
  rw [dite_eq_left hex]
  have heq2 : hex.choose.inv = e.inv := hex.choose_spec.2.trans h2.symm
  apply Tower.Lat.ext; intro x
  change hex.choose.inv x ∈ L ↔ e.inv x ∈ L
  rw [heq2]

theorem boardShift_sends (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K)
    (d : ℝ) (L : (P.loc u).Lat) :
    (P.power u d).Sends L (ShaOpsSweetspotV2.boardShift P u d L) := by
  obtain ⟨e, h1, h2⟩ := board_power_iso P u d
  rw [boardShift_eq_of_iso P u d L e h1 h2, ← h1]
  intro x hx
  show e.inv (e.hom x) ∈ L
  rw [e.left x]; exact hx

theorem boardShift_le_iff (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K)
    (d : ℝ) {L K : (P.loc u).Lat} :
    ShaOpsSweetspotV2.boardShift P u d L ≤ K ↔ (P.power u d).Sends L K := by
  obtain ⟨e, h1, h2⟩ := board_power_iso P u d
  rw [boardShift_eq_of_iso P u d L e h1 h2]
  constructor
  · intro h x hx
    exact h (show e.inv (P.power u d x) ∈ L by rw [← h1, e.left x]; exact hx)
  · intro h y hy
    have := h (show e.inv y ∈ L from hy)
    rw [← h1] at this
    rwa [e.right y] at this

theorem boardShift_mono (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K) (d : ℝ) :
    Monotone (ShaOpsSweetspotV2.boardShift P u d) := fun _ _ h =>
  (boardShift_le_iff P u d).mpr fun _ hx => boardShift_sends P u d _ (h hx)

theorem boardShift_zero (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K)
    (L : (P.loc u).Lat) :
    ShaOpsSweetspotV2.boardShift P u 0 L = L := by
  obtain ⟨e, h1, h2⟩ := board_power_iso P u 0
  rw [boardShift_eq_of_iso P u 0 L e h1 h2]
  apply Tower.Lat.ext; intro x
  change e.inv x ∈ L ↔ x ∈ L
  rw [h2, neg_zero, board_power_zero]; rfl

theorem boardShift_add (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K)
    (x y : ℝ) (L : (P.loc u).Lat) :
    ShaOpsSweetspotV2.boardShift P u (x + y) L =
      ShaOpsSweetspotV2.boardShift P u x (ShaOpsSweetspotV2.boardShift P u y L) := by
  obtain ⟨e, h1, h2⟩ := board_power_iso P u (x + y)
  obtain ⟨ex, hx1, hx2⟩ := board_power_iso P u x
  obtain ⟨ey, hy1, hy2⟩ := board_power_iso P u y
  rw [boardShift_eq_of_iso P u (x + y) L e h1 h2,
      boardShift_eq_of_iso P u x _ ex hx1 hx2,
      boardShift_eq_of_iso P u y L ey hy1 hy2]
  apply Tower.Lat.ext; intro z
  change e.inv z ∈ L ↔ ey.inv (ex.inv z) ∈ L
  have hmul : P.power u (-(x + y)) = P.power u (-y) * P.power u (-x) := by
    rw [show -(x + y) = -y + -x by ring, board_power_mul]
  have heq : e.inv z = ey.inv (ex.inv z) := by rw [h2, hy2, hx2, hmul]; rfl
  rw [heq]

theorem boardShift_down (P : Board D W s) (u : ShaAvImpossibleV1.FinPlace D.K)
    (d r : ℝ) (L : (P.loc u).Lat) :
    ShaOpsSweetspotV2.boardShift P u d (L.down r) =
      (ShaOpsSweetspotV2.boardShift P u d L).down r := by
  obtain ⟨e, h1, h2⟩ := board_power_iso P u d
  rw [boardShift_eq_of_iso P u d (L.down r) e h1 h2,
      boardShift_eq_of_iso P u d L e h1 h2]
  apply Tower.Lat.ext; intro x
  change (∃ y ∈ L, (P.loc u).roll r y = e.inv x) ↔
    (∃ z, e.inv z ∈ L ∧ (P.loc u).roll r z = x)
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨e.hom y, ?_, ?_⟩
    · rwa [e.left y]
    · have := congrArg e.hom he
      rw [e.right x] at this
      exact (e.hom.rolls r y).symm.trans this
  · rintro ⟨z, hz, he⟩
    refine ⟨e.inv z, hz, ?_⟩
    rw [← he]
    exact (e.inv.rolls r z).symm

theorem subPart_mono {H : Stage} {M : H.Motion} {T : Tower M} (U : T.Sub)
    {L L' K K' : T.Lat} (hL : L ≤ L') (hK : K ≤ K') :
    subPart U L K ≤ subPart U L' K' := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact AddSubgroup.mem_sup.mpr ⟨y, ⟨hL hy.1, hy.2⟩, z, hK hz, rfl⟩

theorem sends_subPart {H : Stage} {M : H.Motion} {T T' : Tower M} {g : Tower.Hom T T'}
    {U : T.Sub} {U' : T'.Sub} {L K : T.Lat} {L' K' : T'.Lat}
    (hU : g.Carries U U') (hL : g.Sends L L') (hK : g.Sends K K') :
    g.Sends (subPart U L K) (subPart U' L' K') := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [map_add]
  exact AddSubgroup.mem_sup.mpr ⟨g y, ⟨hL hy.1, hU hy.2⟩, g z, hK hz, rfl⟩

theorem adjustFixed_mono [TapeTheoryFull] (S : FoldedSqFull D) (B : S.tape.Hist)
    (s : S.menu) (u : ShaAvImpossibleV1.FinPlace D.K) : Monotone (adjustFull S B s u) := by
  induction B with
  | nil => exact monotone_id
  | cons m B ih =>
    intro L K h
    rw [adjustFull_cons, adjustFull_cons]
    split
    · exact subPart_mono _ (ih h) (boardShift_mono _ u m.d (ih h))
    · exact ih h

theorem adjustFixed_eq [TapeTheoryFull] (S : FoldedSqFull D) {B : S.tape.Hist}
    (s : S.menu) (u : ShaAvImpossibleV1.FinPlace D.K) (h : History.At (fun v => v.1 ≠ u.1) B)
    (L : ((S.slot s).loc u).Lat) : adjustFull S B s u L = L := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    have hm : m.v.1 ≠ u.1 := h m (List.mem_cons_self ..)
    have hB : History.At (fun v => v.1 ≠ u.1) B := fun x hx => h x (List.mem_cons_of_mem m hx)
    rw [adjustFull_cons, ite_eq_right (Ne.symm hm), ih hB]

theorem basesWithFixed_ram [TapeTheoryFull] (S : FoldedSqFull D) {B : S.tape.Hist}
    (ha : B.Active) (s : S.menu) {u : ShaAvImpossibleV1.FinPlace D.K}
    (hu : ¬ ShaAvCoarseV1.Unram D.K u.1) :
    basesWithFull S B s u = (S.slot s).base u :=
  adjustFixed_eq S s u (fun m hm e => hu (e ▸ ha m hm)) _

theorem clipsFixed_le [TapeTheoryFull] (S : FoldedSqFull D) {B : S.tape.Hist}
    (ha : B.Active) (s : S.menu) (p : FeeProbe D) (u : ShaAvImpossibleV1.FinPlace D.K) :
    clipsFull S B s p u ≤ basesWithFull S B s u := by
  unfold clipsFull
  split_ifs with hu
  · exact le_rfl
  · rw [basesWithFixed_ram S ha s hu]
    exact S.shrink_le s p u

/-! ## 2. CabinetFull / Plate / Fee Helpers (Reusing `V05e/f/g`) -/

theorem good_chargedFixed [TapeTheoryFull] (S : FoldedSqFull D) (B : S.tape.Hist)
    (s : S.menu) (w : ℝ) {X : (S.slot s).obj.Cut} :
    (chargedWithFull S B s w).Good X ↔ ((S.slot s).can 0).Good X :=
  (WC.Bundle.good_modify _).trans (plate_good_can (S.slot s) w)

theorem good_clippedFixed [TapeTheoryFull] (S : FoldedSqFull D) (B : S.tape.Hist)
    (s : S.menu) (p : FeeProbe D) (w : ℝ) {X : (S.slot s).obj.Cut} :
    (clippedFull S B s p w).Good X ↔ ((S.slot s).can 0).Good X :=
  (WC.Bundle.good_modify _).trans (plate_good_can (S.slot s) w)

theorem mem_shrink_iff {C : CabinetFull D} (s : C.menu) (p : FeeProbe D)
    (u : ShaAvImpossibleV1.FinPlace D.K) {x : (C.slot s).loc u} :
    x ∈ C.shrink s p u ↔ x ∈ (C.slot s).base u ∧
      ∀ T ∈ p.extra, (C.slot s).hot u T x ∈ (C.slot s).base u := by
  rw [cabinet_shrink_eq_imposeSet C s p u]
  exact Tower.Lat.mem_imposeSet

theorem fee_invalid_eq_zero {C : CabinetFull D} {f : Fee D} (hf : ¬ f.Valid C.menu) :
    C.fee f = 0 :=
  dite_eq_right hf

theorem extra_lb_of_deg {C : CabinetFull D} (s : C.menu) (p : FeeProbe D) {c : ℝ}
    (h : ∀ X, ((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s + c)) :
    -c ≤ C.extra s p := by
  unfold CabinetFull.extra
  have hle : (C.shrunk s p s.val.width).deg (C.probe s p) ≤ ↑(C.ordinary s + c) := by
    have hi := WC.Bundle.integral_shrink ((C.slot s).can s.val.width)
      (C.shrink s p) (C.shrink_fin s p) (C.shrink_le s p)
    have hmap := WC.Bundle.Integral.map_inj' hi (fun _ _ e => e) (C.probe s p)
    erw [Stage.Obj.Hom.id_map] at hmap
    exact hmap.trans (h (C.probe s p))
  rw [le_sub_comm, sub_neg_eq_add]
  cases hd : (C.shrunk s p s.val.width).deg (C.probe s p) with
  | bot =>
    have h0 := h ⊥
    rw [WC.Bundle.deg_bot' ((C.slot s).can s.val.width), ← WithBot.coe_zero,
        WithBot.coe_le_coe] at h0
    change (C.shrunk s p s.val.width).price (C.probe s p) ≤ C.ordinary s + c
    have hpb : (C.shrunk s p s.val.width).price (C.probe s p) = 0 := by
      unfold WC.Bundle.price
      rw [show (C.shrunk s p s.val.width).deg (C.probe s p) = ⊥ from hd]
      rfl
    rw [hpb]; exact h0
  | coe r =>
    rw [hd] at hle
    have hpr : (C.shrunk s p s.val.width).price (C.probe s p) = r :=
      WC.Bundle.price_eq _ hd
    rw [hpr]
    exact WithBot.coe_le_coe.mp hle

theorem ordinary_lb_of_deg {C : CabinetFull D} (s : C.menu) {c : ℝ}
    (h : ∀ X, ((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s + c)) :
    -c ≤ C.ordinary s := by
  have h0 := h ⊥
  rw [WC.Bundle.deg_bot' ((C.slot s).can s.val.width), ← WithBot.coe_zero,
      WithBot.coe_le_coe] at h0
  linarith

theorem fee_lb_of_deg {C : CabinetFull D} {f : Fee D} {c : ℝ}
    (h : ∀ (s : C.menu) X, ((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s + c))
    (hc : 0 ≤ c) : -c ≤ C.fee f := by
  by_cases hf : f.Valid C.menu
  · cases hp : f.probe with
    | none =>
      have : f = Fee.ordinary f.slot := by cases f; cases hp; rfl
      rw [this, cabinet_fee_ordinary C ⟨f.slot, hf.mem⟩]
      exact ordinary_lb_of_deg ⟨f.slot, hf.mem⟩ (h ⟨f.slot, hf.mem⟩)
    | some p =>
      have : f = ⟨f.slot, some p⟩ := by cases f; cases hp; rfl
      rw [this, cabinet_fee_extra C (s := ⟨f.slot, hf.mem⟩) (this ▸ hf)]
      exact extra_lb_of_deg ⟨f.slot, hf.mem⟩ p (h ⟨f.slot, hf.mem⟩)
  · rw [fee_invalid_eq_zero hf]; exact neg_nonpos.mpr hc

end Helpers

end Conjectures.Bsd.FsRebuildFixed.ChargeCore

end

end FR04cChargeCore

section FR01dOpPowers

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/{Exponent,Power}.lean`).

Constructive pure-germ proof of `qExponent_hasSt` (via sample-wise factorial
and a `ℚ`-basis of `ℝ` — zero overspill needed), `qLog_hasSt`, `qScalar_*`,
`qpow_*`, `integral_qpow`, `good_qpow`, `rat_qpow`, and `HasSt` calculus.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpExt

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Op
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.FsRebuildFixed.OpExt

section ExponentAndPower

/-! ## 1. `HasSt` Helpers -/

theorem hasSt_of_abs_le {x : Hy ℝ} {a : ℝ} {δ : Hy ℝ}
    (hδ : Much (2 : Hy ℝ) δ (1 : Hy ℝ)) (h : |x - std a| ≤ δ) : HasSt x a := by
  intro hg
  apply hδ
  obtain ⟨k, hk⟩ := grow_two_iff.mp hg
  refine grow_two_iff.mpr ⟨k, ?_⟩
  have h1 : |x - std a| ≤ |δ| := h.trans (le_abs_self _)
  calc |(1 : Hy ℝ)| ≤ (2 : Hy ℝ) ^ k * |x - std a| := hk
    _ ≤ (2 : Hy ℝ) ^ k * |δ| := by gcongr

theorem hasSt_zero : HasSt (0 : Hy ℝ) 0 := by
  refine hasSt_of_abs_le (δ := 0) ?_ ?_
  · intro hg
    obtain ⟨k, hk⟩ := grow_two_iff.mp hg
    rw [abs_zero, mul_zero, abs_one] at hk
    exact not_le_of_gt (by norm_num : (0 : Hy ℝ) < 1) hk
  · rw [show std (0 : ℝ) = (0 : Hy ℝ) from hy_zero_eq.symm, sub_self, abs_zero]

theorem hasSt_std (a : ℝ) : HasSt (std a) a := by
  refine hasSt_of_abs_le (δ := 0) ?_ (by rw [sub_self, abs_zero])
  intro hg
  obtain ⟨k, hk⟩ := grow_two_iff.mp hg
  rw [abs_zero, mul_zero, abs_one] at hk
  exact not_le_of_gt (by norm_num : (0 : Hy ℝ) < 1) hk

theorem much_one_add {x y : Hy ℝ} (hx : Much (2 : Hy ℝ) x (1 : Hy ℝ))
    (hy : Much (2 : Hy ℝ) y (1 : Hy ℝ)) : Much (2 : Hy ℝ) (x + y) (1 : Hy ℝ) := by
  intro hg
  obtain ⟨k, hk⟩ := grow_two_iff.mp hg
  have h1 := much_two_lt hx (k + 1)
  have h2 := much_two_lt hy (k + 1)
  have hsum : (2 : Hy ℝ) ^ k * |x + y| ≤
      (2 : Hy ℝ) ^ k * |x| + (2 : Hy ℝ) ^ k * |y| := by
    calc (2 : Hy ℝ) ^ k * |x + y|
        ≤ (2 : Hy ℝ) ^ k * (|x| + |y|) := by gcongr; exact abs_add_le x y
      _ = _ := mul_add ..
  have hhalf : (2 : Hy ℝ) ^ k * |x| + (2 : Hy ℝ) ^ k * |y| < |(1 : Hy ℝ)| := by
    have : (2 : Hy ℝ) ^ (k + 1) = 2 * (2 : Hy ℝ) ^ k := by rw [pow_succ]; ring
    rw [this] at h1 h2
    linarith
  exact not_lt_of_ge hk (hsum.trans_lt hhalf)

theorem much_one_smul_std (c : ℝ) {x : Hy ℝ} (hx : Much (2 : Hy ℝ) x (1 : Hy ℝ)) :
    Much (2 : Hy ℝ) (std c * x) (1 : Hy ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |c|
  have hcm : |std c| ≤ (2 : Hy ℝ) ^ m := by
    have h1 : |c| ≤ (2 : ℝ) ^ m := by
      have : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self.le : m ≤ 2 ^ m)
      linarith
    have h2 : |std c| = std |c| := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc, abs_of_nonneg (show (0 : Hy ℝ) ≤ std c from by rw [hy_zero_eq]; exact std_strictMono.monotone hc)]
      · rw [abs_of_nonpos hc, abs_of_nonpos (show std c ≤ (0 : Hy ℝ) from by rw [hy_zero_eq]; exact std_strictMono.monotone hc)]
        change -std c = std (-c)
        exact neg_eq_of_add_eq_zero_left (by rw [← std_add, neg_add_cancel]; exact hy_zero_eq.symm)
    have hpow : ∀ t : ℕ, std ((2 : ℝ) ^ t) = (2 : Hy ℝ) ^ t := fun t => by
      induction t with
      | zero => rw [pow_zero, pow_zero]; exact hy_one_eq.symm
      | succ t ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
    rw [h2]; exact (std_strictMono.monotone h1).trans_eq (hpow m)
  intro hg
  obtain ⟨k, hk⟩ := grow_two_iff.mp hg
  have hlt := much_two_lt hx (k + m)
  have hle : (2 : Hy ℝ) ^ k * |std c * x| ≤ (2 : Hy ℝ) ^ (k + m) * |x| := by
    rw [abs_mul, pow_add]
    calc (2 : Hy ℝ) ^ k * (|std c| * |x|)
        ≤ (2 : Hy ℝ) ^ k * ((2 : Hy ℝ) ^ m * |x|) := by gcongr
      _ = (2 : Hy ℝ) ^ k * (2 : Hy ℝ) ^ m * |x| := by ring
  exact not_lt_of_ge hk (hle.trans_lt hlt)

theorem hasSt_add {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x + y) (a + b) := by
  have heq : x + y - std (a + b) = (x - std a) + (y - std b) := by rw [std_add]; ring
  change Much 2 (x + y - std (a + b)) 1
  rw [heq]; exact much_one_add hx hy

theorem hasSt_rat_mul (q : ℚ) {x : Hy ℝ} {a : ℝ} (hx : HasSt x a) :
    HasSt (std (q : ℝ) * x) ((q : ℝ) * a) := by
  have heq : std (q : ℝ) * x - std ((q : ℝ) * a) = std (q : ℝ) * (x - std a) := by rw [std_mul]; ring
  change Much 2 (std (q : ℝ) * x - std ((q : ℝ) * a)) 1
  rw [heq]; exact much_one_smul_std (q : ℝ) hx

theorem hasSt_mul_std {x : Hy ℝ} {a b : ℝ} (hx : HasSt x a) :
    HasSt (x * std b) (a * b) := by
  have heq : x * std b - std (a * b) = std b * (x - std a) := by rw [std_mul]; ring
  change Much 2 (x * std b - std (a * b)) 1
  rw [heq]; exact much_one_smul_std b hx

theorem hasSt_strict_lt {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) (hab : a < b) :
    x < y := by
  by_contra hge
  push Not at hge
  have hpos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (b - a))
  have h1 := much_two_lt hx k
  have h2 := much_two_lt hy k
  have h2k_pos : (0 : Hy ℝ) < (2 : Hy ℝ) ^ k := by positivity
  have hba : std (2 : ℝ) < (2 : Hy ℝ) ^ k * std (b - a) := by
    have hr : (2 : ℝ) < (2 : ℝ) ^ k * (b - a) := by
      have hm : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self.le : k ≤ 2 ^ k)
      have := (div_lt_iff₀ hpos).mp hk
      nlinarith
    have hpow : ∀ t : ℕ, std ((2 : ℝ) ^ t) = (2 : Hy ℝ) ^ t := fun t => by
      induction t with
      | zero => rw [pow_zero, pow_zero]; exact hy_one_eq.symm
      | succ t ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
    have := std_strictMono hr
    rwa [std_mul, hpow k] at this
  have hdiff : std (b - a) ≤ (y - std b) * (-1) + (x - std a) := by
    have : std b - std a = std (b - a) := by
      have := std_add (b - a) a; rw [sub_add_cancel] at this; linarith
    linarith
  have hbound : std (b - a) ≤ |x - std a| + |y - std b| :=
    hdiff.trans (by
      have h' : (y - std b) * (-1) = -(y - std b) := by ring
      rw [h']
      linarith [neg_le_abs (y - std b), le_abs_self (x - std a)])
  have hmul : (2 : Hy ℝ) ^ k * std (b - a) ≤
      (2 : Hy ℝ) ^ k * |x - std a| + (2 : Hy ℝ) ^ k * |y - std b| := by
    calc _ ≤ (2 : Hy ℝ) ^ k * (|x - std a| + |y - std b|) := by gcongr
      _ = _ := mul_add ..
  have h2eq : std (2 : ℝ) = (2 : Hy ℝ) := rfl
  rw [abs_one] at h1 h2
  rw [h2eq] at hba
  change (2 : Hy ℝ) ^ k * |x - std a| < 1 at h1
  change (2 : Hy ℝ) ^ k * |y - std b| < 1 at h2
  linarith

/-! ## 2. Constructive `qExponent_hasSt` (`Op/Exponent.lean`, zero overspill!) -/

theorem prime_log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private theorem factorial_small {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n)) :
    ∃ (j : Stage) (nv : Sample → ℕ) (fk : Sample → ℕ),
      germ j nv = n ∧
      (∀ᶠ w in base j, 0 < fk w ∧ (fk w).factorial ^ 2 ≤ nv w) ∧
      (∀ m : ℕ, ∀ᶠ w in base j, m ≤ fk w) ∧
      Much (2 : Hy ℝ) (germ j (fun w => ((fk w).factorial : ℝ))) (hnatToReal n) := by
  obtain ⟨j, nv, hnv⟩ := hy_single_germ n
  let fk : Sample → ℕ := fun w => Nat.findGreatest (fun m => m.factorial ^ 2 ≤ nv w) (nv w)
  have hge : ∀ m : ℕ, ∀ᶠ w in base j, m ≤ fk w := by
    intro m
    have hle1 : std (((m.factorial ^ 2 : ℕ) : ℝ)) ≤ hnatToReal n :=
      std_le_of_much_one hn _
    have hle2 : ∀ᶠ w in base j, ((m.factorial ^ 2 : ℕ) : ℝ) ≤ (nv w : ℝ) := by
      have hn' : hnatToReal n = germ j (fun w => (nv w : ℝ)) := by
        unfold hnatToReal; rw [← hnv, hyMap_germ]
      rw [hn', ← germ_const j (((m.factorial ^ 2 : ℕ) : ℝ))] at hle1
      exact (hyPred₂_iff (· ≤ ·)).mp hle1
    have hle_m : ∀ᶠ w in base j, m ≤ nv w := by
      have hm1 : std (m : ℝ) ≤ hnatToReal n := std_le_of_much_one hn (m : ℝ)
      have hn' : hnatToReal n = germ j (fun w => (nv w : ℝ)) := by
        unfold hnatToReal; rw [← hnv, hyMap_germ]
      rw [hn', ← germ_const j (m : ℝ)] at hm1
      exact ((hyPred₂_iff (· ≤ ·)).mp hm1).mono fun w hw => by exact_mod_cast hw
    filter_upwards [hle2, hle_m] with w hw hmw
    exact Nat.le_findGreatest hmw (by exact_mod_cast hw)
  have hspec : ∀ᶠ w in base j, 0 < fk w ∧ (fk w).factorial ^ 2 ≤ nv w := by
    have h1_le : ∀ᶠ w in base j, 1 ≤ nv w := by
      have hm1 : std (1 : ℝ) ≤ hnatToReal n := std_le_of_much_one hn (1 : ℝ)
      have hn' : hnatToReal n = germ j (fun w => (nv w : ℝ)) := by
        unfold hnatToReal; rw [← hnv, hyMap_germ]
      rw [hn', ← germ_const j (1 : ℝ)] at hm1
      exact ((hyPred₂_iff (· ≤ ·)).mp hm1).mono fun _ hw => by exact_mod_cast hw
    filter_upwards [hge 1, h1_le] with w hw1 hnv1
    exact ⟨hw1, Nat.findGreatest_spec (P := fun m => m.factorial ^ 2 ≤ nv w) (m := 1) hnv1 (by simpa using hnv1)⟩
  have hmuch : Much (2 : Hy ℝ) (germ j (fun w => ((fk w).factorial : ℝ))) (hnatToReal n) := by
    have hn' : hnatToReal n = germ j (fun w => (nv w : ℝ)) := by
      unfold hnatToReal; rw [← hnv, hyMap_germ]
    have hfk_nn : (0 : Hy ℝ) ≤ germ j (fun w => ((fk w).factorial : ℝ)) := by
      rw [hy_zero_eq, ← germ_const j (0 : ℝ)]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
    have hn_nn : (0 : Hy ℝ) ≤ hnatToReal n := hnatToReal_nonneg n
    have hsq : germ j (fun w => ((fk w).factorial : ℝ)) ^ 2 ≤ hnatToReal n := by
      rw [hn', show germ j (fun w => ((fk w).factorial : ℝ)) ^ 2 =
          germ j (fun w => ((fk w).factorial : ℝ) ^ 2) by
          rw [pow_two, germ_mul']; exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => (pow_two _).symm)]
      exact (hyPred₂_iff (· ≤ ·)).mpr (hspec.mono fun w hw => by exact_mod_cast hw.2)
    intro hg
    obtain ⟨k, hk⟩ := grow_two_iff.mp hg
    rw [abs_of_nonneg hn_nn, abs_of_nonneg hfk_nn] at hk
    have hlt := much_two_lt hn (2 * k + 1)
    rw [abs_one, mul_one, abs_of_nonneg hn_nn] at hlt
    have hn_pos := hnatToReal_pos_of_much hn
    have hsq_le : hnatToReal n ^ 2 ≤ (2 : Hy ℝ) ^ (2 * k) * germ j (fun w => ((fk w).factorial : ℝ)) ^ 2 := by
      calc hnatToReal n ^ 2
          ≤ ((2 : Hy ℝ) ^ k * germ j (fun w => ((fk w).factorial : ℝ))) ^ 2 := by gcongr
        _ = (2 : Hy ℝ) ^ (2 * k) * germ j (fun w => ((fk w).factorial : ℝ)) ^ 2 := by ring
    have hbad : hnatToReal n ^ 2 ≤ (2 : Hy ℝ) ^ (2 * k) * hnatToReal n :=
      hsq_le.trans (by gcongr)
    have hbad2 : hnatToReal n ≤ (2 : Hy ℝ) ^ (2 * k) := by
      nlinarith
    have h2k : (2 : Hy ℝ) ^ (2 * k) ≤ (2 : Hy ℝ) ^ (2 * k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    exact not_lt_of_ge (hbad2.trans h2k) hlt
  exact ⟨j, nv, fk, hnv, hspec, hge, hmuch⟩

private theorem approx_exp {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n))
    (j : Stage) (nv fk : Sample → ℕ) (hnv : germ j nv = n)
    (hge : ∀ m : ℕ, ∀ᶠ w in base j, m ≤ fk w)
    (hmuch : Much (2 : Hy ℝ) (germ j (fun w => ((fk w).factorial : ℝ))) (hnatToReal n))
    (a : ℝ) :
    ∃ y : Hy ℝ, HasSt (y / hnatToReal n) a ∧ ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * y := by
  let zv : Sample → ℤ := fun w => ⌊a * (nv w : ℝ) / ((fk w).factorial : ℝ)⌋
  let fv : Sample → ℝ := fun w => ((fk w).factorial : ℝ)
  let y : Hy ℝ := germ j (fun w => (zv w : ℝ) * fv w)
  have hfact_pos : ∀ w, 0 < fv w := fun w => Nat.cast_pos.mpr (Nat.factorial_pos (fk w))
  have hdiff : |y - std a * hnatToReal n| ≤ germ j fv := by
    have hn' : hnatToReal n = germ j (fun w => (nv w : ℝ)) := by
      unfold hnatToReal; rw [← hnv, hyMap_germ]
    have ha' : std a = germ j (fun _ => a) := (germ_const j a).symm
    rw [hn', ha', germ_mul', show y - germ j (fun w => a * (nv w : ℝ)) =
        germ j (fun w => (zv w : ℝ) * fv w - a * (nv w : ℝ)) from germ_sub' ..]
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [show -germ j fv = germ j (fun w => -fv w) from germ_neg' ..]
      refine (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun w => ?_)
      have hp := hfact_pos w
      have hfl1 := (le_div_iff₀ hp).mp (Int.floor_le (a * (nv w : ℝ) / fv w))
      have hfl2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a * (nv w : ℝ) / fv w))
      linarith
    · refine (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun w => ?_)
      have hp := hfact_pos w
      have hfl1 := (le_div_iff₀ hp).mp (Int.floor_le (a * (nv w : ℝ) / fv w))
      have hfl2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a * (nv w : ℝ) / fv w))
      linarith
  have hst : HasSt (y / hnatToReal n) a := by
    have hn_pos := hnatToReal_pos_of_much hn
    refine hasSt_of_abs_le (δ := germ j fv / hnatToReal n) ?_ ?_
    · intro hg
      apply hmuch
      obtain ⟨k, hk⟩ := grow_two_iff.mp hg
      refine grow_two_iff.mpr ⟨k, ?_⟩
      have hdiv : |germ j fv / hnatToReal n| = |germ j fv| / |hnatToReal n| := abs_div ..
      rw [abs_one] at hk
      rw [hdiv] at hk
      have h1 := mul_le_mul_of_nonneg_right hk (abs_nonneg (hnatToReal n))
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr hn_pos.ne')] at h1
      exact h1
    · have heq : y / hnatToReal n - std a = (y - std a * hnatToReal n) / hnatToReal n := by
        rw [sub_div, mul_div_cancel_right₀ _ hn_pos.ne']
      rw [heq, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right hdiff hn_pos.le
  refine ⟨y, hst, fun q => ?_⟩
  let z : Hy ℤ := germ j (fun w => zv w * ((fk w).factorial / q.den : ℕ) * q.num)
  refine ⟨z, ?_⟩
  have hzq : hintToReal z = germ j (fun w => ((zv w * ((fk w).factorial / q.den : ℕ) * q.num : ℤ) : ℝ)) := by
    unfold hintToReal; exact hyMap_germ ..
  have hqy : std (q : ℝ) * y = germ j (fun w => (q : ℝ) * ((zv w : ℝ) * fv w)) := by
    rw [← germ_const j (q : ℝ), germ_mul']
  rw [hzq, hqy]
  apply germ_eq.mpr
  filter_upwards [hge q.den] with w hw
  have hdvd : q.den ∣ (fk w).factorial := Nat.dvd_factorial q.den_pos hw
  have hdiv_cast : (((fk w).factorial / q.den : ℕ) : ℝ) * (q.den : ℝ) = fv w := by
    have hmul : (fk w).factorial / q.den * q.den = (fk w).factorial := Nat.div_mul_cancel hdvd
    change (((fk w).factorial / q.den : ℕ) : ℝ) * (q.den : ℝ) = ((fk w).factorial : ℝ)
    rw [← Nat.cast_mul, hmul]
  rw [Rat.cast_def]
  have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp [hden_ne]
  linear_combination (zv w : ℝ) * (q.num : ℝ) * hdiv_cast

theorem qExponent_hasSt {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ) :
    HasSt (hintToReal (qExponent n p d) / hnatToReal n) (d / Real.log p.val) := by
  obtain ⟨j, nv, fk, hnv, _, hge, hmuch⟩ := factorial_small hn
  let b := Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun i => approx_exp hn j nv fk hnv hge hmuch (b i)
  let f : ℝ →ₗ[ℚ] Hy ℝ := b.constr ℚ (fun i => y i)
  have hf : ∀ a : ℝ, HasSt (f a / hnatToReal n) a ∧ ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * f a := by
    intro a
    have ha : a ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [show f (b i) = y i from b.constr_basis ..]
      exact ⟨hy i, he i⟩
    | zero =>
      rw [map_zero, zero_div]
      refine ⟨hasSt_zero, fun _ => ⟨0, ?_⟩⟩
      rw [mul_zero]; unfold hintToReal; rw [show (0 : Hy ℤ) = std (0 : ℤ) from hy_zero_eq, hyMap_std]; simp [hy_zero_eq]
    | add x y' _ _ hx hy' =>
      rw [map_add, add_div]
      refine ⟨hasSt_add hx.1 hy'.1, fun q => ?_⟩
      obtain ⟨zx, hzx⟩ := hx.2 q
      obtain ⟨zy, hzy⟩ := hy'.2 q
      refine ⟨zx + zy, ?_⟩
      rw [mul_add, ← hzx, ← hzy]
      obtain ⟨jx, x1, hx1⟩ := hy_single_germ zx
      obtain ⟨jy, y1, hy1⟩ := hy_single_germ zy
      let jt := jx.joint jy
      let q1 := Reidx.grow (Stage.le_joint_left jx jy)
      let q2 := Reidx.grow (Stage.le_joint_right jx jy)
      have hx' : zx = germ jt (fun w => x1 (q1 w)) := hx1.symm.trans (germ_reidx q1 x1).symm
      have hy'' : zy = germ jt (fun w => y1 (q2 w)) := hy1.symm.trans (germ_reidx q2 y1).symm
      unfold hintToReal
      rw [hx', hy'', germ_add', hyMap_germ, hyMap_germ, hyMap_germ, germ_add']
      exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => by push_cast; rfl)
    | smul q x _ hx =>
      rw [map_smul]
      refine ⟨?_, fun r => by
        change ∃ z, hintToReal z = std (r : ℝ) * (std (q : ℝ) * f x)
        rw [← mul_assoc, ← std_mul, ← Rat.cast_mul]; exact hx.2 (r * q)⟩
      change HasSt (std (q : ℝ) * f x / hnatToReal n) ((q : ℝ) * x)
      rw [mul_div_assoc]
      exact hasSt_rat_mul q hx.1
  have lift : ∀ a : ℝ, ∃ z : Hy ℤ, hintToReal z = f (a / Real.log p.val) := fun a => by
    obtain ⟨z, hz⟩ := (hf (a / Real.log p.val)).2 1
    exact ⟨z, by rwa [Rat.cast_one, ← hy_one_eq, one_mul] at hz⟩
  choose z hz using lift
  have hinj : Function.Injective hintToReal := by
    intro x y' h
    obtain ⟨jx, x1, hx1⟩ := hy_single_germ x
    obtain ⟨jy, y1, hy1⟩ := hy_single_germ y'
    let jt := jx.joint jy
    let q1 := Reidx.grow (Stage.le_joint_left jx jy)
    let q2 := Reidx.grow (Stage.le_joint_right jx jy)
    have hx' : x = germ jt (fun w => x1 (q1 w)) := hx1.symm.trans (germ_reidx q1 x1).symm
    have hy'' : y' = germ jt (fun w => y1 (q2 w)) := hy1.symm.trans (germ_reidx q2 y1).symm
    rw [hx', hy''] at h ⊢
    unfold hintToReal at h
    rw [hyMap_germ, hyMap_germ] at h
    exact germ_eq.mpr ((germ_eq.mp h).mono fun _ hw => Int.cast_inj.mp hw)
  let g : ℝ →+ Hy ℤ :=
    { toFun := z
      map_zero' := hinj (by
        rw [hz, zero_div, map_zero]
        unfold hintToReal; rw [show (0 : Hy ℤ) = std (0 : ℤ) from hy_zero_eq, hyMap_std]; exact hy_zero_eq.symm)
      map_add' := fun x y' => hinj (by
        rw [hz, add_div, map_add, ← hz, ← hz]
        obtain ⟨jx, x1, hx1⟩ := hy_single_germ (z x)
        obtain ⟨jy, y1, hy1⟩ := hy_single_germ (z y')
        let jt := jx.joint jy
        let q1 := Reidx.grow (Stage.le_joint_left jx jy)
        let q2 := Reidx.grow (Stage.le_joint_right jx jy)
        have hx' : z x = germ jt (fun w => x1 (q1 w)) := hx1.symm.trans (germ_reidx q1 x1).symm
        have hy'' : z y' = germ jt (fun w => y1 (q2 w)) := hy1.symm.trans (germ_reidx q2 y1).symm
        unfold hintToReal
        rw [hx', hy'', germ_add', hyMap_germ, hyMap_germ, hyMap_germ, germ_add']
        exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => by push_cast; rfl)) }
  exact Classical.epsilon_spec (p := fun g' : ℝ →+ Hy ℤ =>
      ∀ a : ℝ, HasSt (hintToReal (g' a) / hnatToReal n) (a / Real.log p.val))
    ⟨g, fun a => by change HasSt (hintToReal (z a) / hnatToReal n) _; rw [hz]; exact (hf _).1⟩ d

theorem qExponent_strictMono {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) : StrictMono (qExponent n p) := by
  intro d e hde
  have hlt := hasSt_strict_lt (qExponent_hasSt hn p d) (qExponent_hasSt hn p e)
    (div_lt_div_of_pos_right hde (prime_log_pos p))
  have hlt2 := (div_lt_div_iff_of_pos_right (hnatToReal_pos_of_much hn)).mp hlt
  obtain ⟨j1, x1, hx1⟩ := hy_single_germ (qExponent n p d)
  obtain ⟨j2, y1, hy1⟩ := hy_single_germ (qExponent n p e)
  let jt := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hx' : qExponent n p d = germ jt (fun w => x1 (q1 w)) := hx1.symm.trans (germ_reidx q1 x1).symm
  have hy' : qExponent n p e = germ jt (fun w => y1 (q2 w)) := hy1.symm.trans (germ_reidx q2 y1).symm
  rw [hx', hy'] at hlt2 ⊢
  unfold hintToReal at hlt2
  rw [hyMap_germ, hyMap_germ] at hlt2
  have hlt_ev : ∀ᶠ w in base jt, ((x1 (q1 w) : ℤ) : ℝ) < ((y1 (q2 w) : ℤ) : ℝ) := by
    by_contra hno
    have hge : ∀ᶠ w in base jt, ((y1 (q2 w) : ℤ) : ℝ) ≤ ((x1 (q1 w) : ℤ) : ℝ) := by
      rcases Ultrafilter.union_mem_iff.mp (show {w | ((x1 (q1 w) : ℤ) : ℝ) < ((y1 (q2 w) : ℤ) : ℝ)} ∪
          {w | ((y1 (q2 w) : ℤ) : ℝ) ≤ ((x1 (q1 w) : ℤ) : ℝ)} ∈ uf.map (trim jt) from
          Filter.Eventually.of_forall fun w => lt_or_ge ((x1 (q1 w) : ℤ) : ℝ) ((y1 (q2 w) : ℤ) : ℝ)) with h | h
      · exact absurd h hno
      · exact h
    exact not_le_of_gt hlt2 ((hyPred₂_iff (· ≤ ·)).mpr hge)
  have hle_ev : ∀ᶠ w in base jt, x1 (q1 w) ≤ y1 (q2 w) := hlt_ev.mono fun _ hw => by exact_mod_cast hw.le
  have hne : germ jt (fun w => x1 (q1 w)) ≠ germ jt (fun w => y1 (q2 w)) := fun he => by
    have he' : germ jt (fun i => ((x1 (q1 i) : ℤ) : ℝ)) = germ jt (fun i => ((y1 (q2 i) : ℤ) : ℝ)) := by
      have := congrArg hintToReal he
      unfold hintToReal at this
      rwa [hyMap_germ, hyMap_germ] at this
    rw [he'] at hlt2; exact lt_irrefl _ hlt2
  exact lt_of_le_of_ne ((hyPred₂_iff (· ≤ ·)).mpr hle_ev) hne

theorem qExponent_nonneg {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ qExponent n p d := by
  simpa using (qExponent_strictMono hn p).monotone hd

def qLog (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) : Hy ℝ :=
  hintToReal (qExponent n p d) * std (Real.log p.val)

theorem qLog_hasSt {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ) : HasSt (qLog n p d / hnatToReal n) d := by
  unfold qLog
  rw [mul_div_right_comm]
  simpa [div_mul_cancel₀ _ (prime_log_pos p).ne'] using hasSt_mul_std (b := Real.log p.val) (qExponent_hasSt hn p d)

theorem qLog_nonneg {n : Hy ℕ} (hn : Much (2 : Hy ℝ) (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ qLog n p d := by
  have hk := qExponent_nonneg hn p hd
  obtain ⟨j, kv, hkv⟩ := hy_single_germ (qExponent n p d)
  unfold qLog hintToReal
  rw [← hkv, hyMap_germ, ← germ_const j (Real.log p.val), germ_mul']
  rw [hy_zero_eq, ← germ_const j (0 : ℝ)]
  rw [← hkv, hy_zero_eq, ← germ_const j (0 : ℤ)] at hk
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hk).mono fun w hw =>
    mul_nonneg (by exact_mod_cast hw) (prime_log_pos p).le)

/-! ## 3. `qScalar` and `qpow` Properties (`Op/Power.lean`) -/

variable {K : Type} [Field K] [NumberField K]

theorem qScalar_ne_zero (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) :
    (qScalar (K := K) n p d) ≠ 0 := by
  obtain ⟨j, kv, hkv⟩ := hy_single_germ (qExponent n p d)
  unfold qScalar
  rw [← hkv, show std p.val = germ j (fun _ => p.val) from (germ_const j p.val).symm, hyMap₂_germ]
  intro h0
  rw [hy_zero_eq, ← germ_const j (0 : K)] at h0
  obtain ⟨w, hw⟩ := (germ_eq.mp h0).exists
  exact zpow_ne_zero (kv w) (by exact_mod_cast p.property.ne_zero) hw

@[simp] theorem qScalar_zero (n : Hy ℕ) (p : Nat.Primes) :
    (qScalar (K := K) n p 0) = 1 := by
  unfold qScalar
  rw [map_zero, hy_zero_eq, hyMap₂_std, zpow_zero]
  exact hy_one_eq.symm

theorem qScalar_add (n : Hy ℕ) (p : Nat.Primes) (d e : ℝ) :
    (qScalar (K := K) n p (d + e)) = qScalar n p d * qScalar n p e := by
  obtain ⟨j1, k1, hk1⟩ := hy_single_germ (qExponent n p d)
  obtain ⟨j2, k2, hk2⟩ := hy_single_germ (qExponent n p e)
  let jt := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have h1 : qExponent n p d = germ jt (fun w => k1 (q1 w)) := hk1.symm.trans (germ_reidx q1 k1).symm
  have h2 : qExponent n p e = germ jt (fun w => k2 (q2 w)) := hk2.symm.trans (germ_reidx q2 k2).symm
  unfold qScalar
  rw [map_add, h1, h2, germ_add',
      show std p.val = germ jt (fun _ => p.val) from (germ_const jt p.val).symm,
      hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, germ_mul']
  exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _)

theorem qScalar_neg (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) :
    (qScalar (K := K) n p (-d)) = (qScalar n p d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← qScalar_add, neg_add_cancel, qScalar_zero]

private theorem exp_zpow_log' (p : Nat.Primes) (k : ℤ) :
    Real.exp ((k : ℝ) * Real.log p.val) = (p.val : ℝ) ^ k := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

variable {S : Obj.{0}} {G : Type} [Group G] [HIdx S]

@[simp] theorem qpow_zero (n : Hy ℕ) (p : Nat.Primes) :
    (qpow (S := S) (K := K) (G := G) n p 0) = 1 := by
  rw [qpow, qScalar_zero, scalar_one]

theorem qpow_add (n : Hy ℕ) (p : Nat.Primes) (d e : ℝ) :
    (qpow (S := S) (K := K) (G := G) n p (d + e)) = qpow n p d * qpow n p e := by
  rw [qpow, qpow, qpow, qScalar_add, scalar_mul]

@[simp] theorem qpow_neg_mul (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) :
    (qpow (S := S) (K := K) (G := G) n p (-d)) * qpow n p d = 1 := by
  rw [← qpow_add, neg_add_cancel, qpow_zero]

@[simp] theorem qpow_mul_neg (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) :
    (qpow (S := S) (K := K) (G := G) n p d) * qpow n p (-d) = 1 := by
  rw [← qpow_add, add_neg_cancel, qpow_zero]

theorem good_qpow {n : Hy ℕ} [Fits S n] (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.Good n (qpow (S := S) (K := K) (G := G) n p d) := by
  have hn := Fits.large (S := S) (n := n)
  have hk := qExponent_nonneg hn p hd
  obtain ⟨j, kv, hkv⟩ := hy_single_germ (qExponent n p d)
  have hk_ev : ∀ᶠ w in base j, 0 ≤ kv w := by
    rw [← hkv, hy_zero_eq, ← germ_const j (0 : ℤ)] at hk
    exact (hyPred₂_iff (· ≤ ·)).mp hk
  have hxs : qScalar (K := K) n p d = germ j (fun w => (p.val : K) ^ kv w) := by
    unfold qScalar
    rw [← hkv, show std p.val = germ j (fun _ => p.val) from (germ_const j p.val).symm, hyMap₂_germ]
  have hqlog : qLog n p d = germ j (fun w => (kv w : ℝ) * Real.log p.val) := by
    unfold qLog hintToReal
    rw [← hkv, hyMap_germ, ← germ_const j (Real.log p.val), germ_mul']
  refine ⟨Pure.supp (pure_scalar _), ?_, ?_⟩
  · obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) (qScalar (K := K) n p d)
    refine (integral_iff_pay hs).mpr ?_
    let jt := r.stage.joint j
    let q1 := Reidx.grow (Stage.le_joint_left r.stage j)
    let q2 := Reidx.grow (Stage.le_joint_right r.stage j)
    have hxe : ∀ᶠ w in base jt, xv (q1 w) = (p.val : K) ^ kv (q2 w) :=
      germ_eq.mp ((germ_reidx q1 xv).trans (hxv.trans (hxs.trans (germ_reidx q2 _).symm)))
    have hke : ∀ᶠ w in base jt, 0 ≤ kv (q2 w) :=
      (q2.eqv.and hk_ev).mono fun w hw => by
        dsimp only [Function.comp_apply] at hw
        change 0 ≤ kv (q2 (trim jt w))
        have h1 : q2 (trim jt w) = trim j w := hw.1
        rw [h1]; exact hw.2
    have hgood : ∀ᶠ w in base jt, IsIntegral ℤ (xv (q1 w)) := by
      filter_upwards [hxe, hke] with w hxw hkw
      rw [hxw, ← Int.toNat_of_nonneg hkw, zpow_natCast]
      exact (isIntegral_natCast _).pow _
    have hgood_r : ∀ᶠ w in base r.stage, IsIntegral ℤ (xv w) := by
      by_contra hno
      have hbad : ∀ᶠ w in base r.stage, ¬ IsIntegral ℤ (xv w) := by
        rcases Ultrafilter.union_mem_iff.mp (show {w | IsIntegral ℤ (xv w)} ∪
            {w | ¬ IsIntegral ℤ (xv w)} ∈ uf.map (trim r.stage) from
            Filter.Eventually.of_forall fun _ => em _) with h | h
        · exact absurd h hno
        · exact h
      have hbad_jt : ∀ᶠ w in base jt, ¬ IsIntegral ℤ (xv (q1 w)) :=
        (q1.eqv.and hbad).mono fun w hw => by
          dsimp only [Function.comp_apply] at hw
          change ¬ IsIntegral ℤ (xv (q1 (trim jt w)))
          have h1 : q1 (trim jt w) = trim r.stage w := hw.1
          rw [h1]; exact hw.2
      exact absurd (hgood.and hbad_jt).exists fun ⟨_, ha, hb⟩ => hb ha
    filter_upwards [hgood_r] with w hw i' j' g'
    classical
    letI := dv w
    rw [Matrix.diagonal_apply]
    split_ifs with hij
    · change IsIntegral ℤ ((Finsupp.single (1 : G) (xv w)) g')
      rw [Finsupp.single_apply]
      by_cases hg : (1 : G) = g'
      · rw [ite_eq_left hg]; exact hw
      · rw [ite_eq_right hg]; exact isIntegral_zero
    · exact isIntegral_zero
  · have harch : hyPred₂ (fun (a : K) (r : ℝ) => ∀ v : Arch K, ‖v a‖ ≤ Real.exp r)
        (qScalar (K := K) n p d) (qLog n p d) := by
      rw [hxs, hqlog]
      refine (hyPred₂_iff _).mpr (Filter.Eventually.of_forall fun w v => ?_)
      rw [exp_zpow_log', map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]
    have hle := logHouse_scalar_le (S := S) (G := G) (qScalar n p d) (qLog_nonneg hn p hd) harch
    have hst := qLog_hasSt hn p d
    have hlt := much_two_lt hst 0
    rw [pow_zero, one_mul, abs_one] at hlt
    have hn_pos := hnatToReal_pos_of_much hn
    have hq_le : qLog n p d ≤ std (d + 1) * hnatToReal n := by
      have : qLog n p d / hnatToReal n - std d ≤ 1 := (le_abs_self _).trans hlt.le
      have h1 : qLog n p d / hnatToReal n ≤ std (d + 1) := by rw [std_add, ← hy_one_eq]; linarith
      exact (div_le_iff₀ hn_pos).mp h1
    have hgrow_std : Grow (2 : Hy ℝ) (std (d + 1) * hnatToReal n) (hnatToReal n) := by
      obtain ⟨m, hm⟩ := exists_nat_gt |d + 1|
      refine grow_two_iff.mpr ⟨m, ?_⟩
      rw [abs_mul, abs_of_pos hn_pos]
      have hpow : ∀ t : ℕ, std ((2 : ℝ) ^ t) = (2 : Hy ℝ) ^ t := fun t => by
        induction t with
        | zero => rw [pow_zero, pow_zero]; exact hy_one_eq.symm
        | succ t ih => rw [pow_succ, pow_succ, std_mul, ih]; rfl
      have h1 : |d + 1| ≤ (2 : ℝ) ^ m := by
        have : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self.le : m ≤ 2 ^ m)
        linarith
      have h2 : |std (d + 1)| = std |d + 1| := by
        rcases le_total 0 (d + 1) with hc | hc
        · rw [abs_of_nonneg hc, abs_of_nonneg (show (0 : Hy ℝ) ≤ std (d + 1) from by rw [hy_zero_eq]; exact std_strictMono.monotone hc)]
        · rw [abs_of_nonpos hc, abs_of_nonpos (show std (d + 1) ≤ (0 : Hy ℝ) from by rw [hy_zero_eq]; exact std_strictMono.monotone hc)]
          exact neg_eq_of_add_eq_zero_left (by rw [← std_add, neg_add_cancel]; exact hy_zero_eq.symm)
      have hle' : |std (d + 1)| ≤ (2 : Hy ℝ) ^ m := by
        rw [h2]; exact (std_strictMono.monotone h1).trans_eq (hpow m)
      exact mul_le_mul_of_nonneg_right hle' hn_pos.le
    obtain ⟨m, hm⟩ := grow_two_iff.mp hgrow_std
    refine grow_two_iff.mpr ⟨m, ?_⟩
    rw [abs_of_nonneg (logHouse_nonneg' _)]
    exact hle.trans (hq_le.trans ((le_abs_self _).trans hm))

@[simp] theorem rat_qpow {n : Hy ℕ} [Fits S n] (p : Nat.Primes) (d : ℝ) :
    Op.Rat n (qpow (S := S) (K := K) (G := G) n p d) := by
  rcases le_total 0 d with hd | hd
  · exact Good.rat (good_qpow p hd)
  · rw [← neg_neg d, qpow, qScalar_neg]
    exact Rat.inv (Good.rat (good_qpow (S := S) (K := K) (G := G) p (neg_nonneg.mpr hd)))

end ExponentAndPower

end Conjectures.Bsd.FsRebuildFixed.OpExt

end

end FR01dOpPowers

section FR03bFsFlow

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/FoldedSq/{Flow,Board,Tilt}.lean`).

`Stamp.{lo_pos, lo_neg, err_nonneg, lo_mono}`, `Tower.Flow` calculus
(`sends_shift`, `shift_le`, `act_mem_shift`, `act_surjective`, `shift_zero`,
`shift_add`, `shift_down`, `idx_shift_self`, `idx_lattice`, `idx_shift`,
`idx_shift_one`), and `Board.tilt` / `Board.Inter` directly over
`ClosureShaAvImpossibleV1` + `FR02WcExtra`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.FsFlow

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

/-! ## 1. `Stamp` Calibration Bounds -/

section StampLemmas

variable (s : Stamp) (q : Nat.Primes)

theorem stamp_width_pos : 0 < s.width :=
  mul_pos s.t_pos s.toBand.ell_pos

theorem stamp_lo_pos {d : ℝ} (hd : 0 ≤ d) : s.lo q d = d / s.b - s.err q :=
  congrArg (· - s.err q) (min_eq_right (div_le_div_of_nonneg_left hd s.pos s.lt.le))

theorem stamp_lo_neg {d : ℝ} (hd : 0 ≤ d) : s.lo q (-d) = -(d / s.a) - s.err q := by
  rw [Stamp.lo, neg_div, neg_div, min_eq_left]
  exact neg_le_neg (div_le_div_of_nonneg_left hd s.pos s.lt.le)

theorem stamp_err_nonneg : 0 ≤ s.err q :=
  div_nonneg (mul_nonneg s.t_pos.le (Real.log_nonneg (by exact_mod_cast q.prop.one_le))) s.pos.le

theorem stamp_lo_mono : Monotone (s.lo q) :=
  fun _ _ h => sub_le_sub_right
    (min_le_min (div_le_div_of_nonneg_right h s.pos.le) (div_le_div_of_nonneg_right h s.pos'.le)) _

end StampLemmas

/-! ## 2. Additive Monotone Functions on `ℝ` -/

private theorem linear_of_monotone_addHom (f : ℝ →+ ℝ) (hf : Monotone f) (x : ℝ) :
    f x = f 1 * x := by
  have hq : ∀ q : ℚ, f (q : ℝ) = f 1 * (q : ℝ) := fun q => by
    have hnat : ∀ n : ℕ, f (n : ℝ) = f 1 * (n : ℝ) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => push_cast; rw [map_add, ih]; ring
    have hint : ∀ z : ℤ, f (z : ℝ) = f 1 * (z : ℝ) := fun z => by
      cases z with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        rw [Int.cast_negSucc, map_neg, hnat (n + 1)]; ring
    have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hmul : (q.den : ℝ) * f (q : ℝ) = (q.num : ℝ) * f 1 := by
      have h1 : f ((q.den : ℕ) • (q : ℝ)) = f (q.num : ℝ) := by
        congr 1; rw [nsmul_eq_mul, Rat.cast_def]; field_simp [hden_ne]
      rw [map_nsmul, nsmul_eq_mul, hint q.num] at h1
      linarith
    have hmul' : f (q : ℝ) * (q.den : ℝ) = f 1 * (q.num : ℝ) := by linarith
    rw [Rat.cast_def] at hmul ⊢
    field_simp [hden_ne]
    linarith
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hf1_nn : 0 ≤ f 1 := by simpa using hf (zero_le_one : (0 : ℝ) ≤ 1)
    by_cases hf1 : f 1 = 0
    · obtain ⟨q, hxq⟩ := exists_rat_gt x
      have := hf hxq.le
      rw [hq q, hf1, zero_mul] at this
      rw [hf1, zero_mul] at hgt
      linarith
    · have hf1_pos : 0 < f 1 := lt_of_le_of_ne hf1_nn (Ne.symm hf1)
      obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (show x < f x / f 1 from (lt_div_iff₀ hf1_pos).mpr (by linarith))
      have := hf hxq.le
      rw [hq q] at this
      have := (lt_div_iff₀ hf1_pos).mp hqlt
      linarith
  · by_contra hlt
    push Not at hlt
    have hf1_nn : 0 ≤ f 1 := by simpa using hf (zero_le_one : (0 : ℝ) ≤ 1)
    by_cases hf1 : f 1 = 0
    · obtain ⟨q, hqx⟩ := exists_rat_lt x
      have := hf hqx.le
      rw [hq q, hf1, zero_mul] at this
      rw [hf1, zero_mul] at hlt
      linarith
    · have hf1_pos : 0 < f 1 := lt_of_le_of_ne hf1_nn (Ne.symm hf1)
      obtain ⟨q, hqgt, hqx⟩ := exists_rat_btwn (show f x / f 1 < x from (div_lt_iff₀ hf1_pos).mpr (by linarith))
      have := hf hqx.le
      rw [hq q] at this
      have := (div_lt_iff₀ hf1_pos).mp hqgt
      linarith

/-! ## 3. `Tower.Flow` Lemmas (`FoldedSq/Flow.lean`) -/

section FlowLemmas

variable {H : Stage} {M : H.Motion} {T : Tower M} (F : T.Flow)

theorem flow_sends_shift (x : ℝ) (L : T.Lat) : (F.act x).Sends L (F.shift x L) :=
  (F.iso x).sends L

theorem flow_shift_le {x : ℝ} {L K : T.Lat} : F.shift x L ≤ K ↔ (F.act x).Sends L K :=
  (F.iso x).lat_le

private theorem lat_ext' {L K : T.Lat} (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

@[simp] theorem flow_act_mem_shift (x : ℝ) (L : T.Lat) (y) :
    F.act x y ∈ F.shift x L ↔ y ∈ L :=
  (F.iso x).apply_mem_lat ..

theorem flow_act_surjective (x : ℝ) : Function.Surjective (F.act x) :=
  (F.iso x).bijective.2

theorem flow_mem_shift (x : ℝ) (L : T.Lat) (y) :
    y ∈ F.shift x L ↔ F.act (-x) y ∈ L := Iff.rfl

@[simp] theorem flow_shift_zero (L : T.Lat) : F.shift 0 L = L :=
  lat_ext' fun y => by
    change F.act (-0) y ∈ L ↔ y ∈ L
    rw [neg_zero, F.zero]
    rfl

theorem flow_shift_add (x y : ℝ) (L : T.Lat) :
    F.shift (x + y) L = F.shift x (F.shift y L) :=
  lat_ext' fun z => by
    rw [flow_mem_shift, flow_mem_shift, flow_mem_shift, add_comm x, neg_add, F.add]
    rfl

theorem flow_shift_down (x : ℝ) (L : T.Lat) (s : ℝ) :
    F.shift x (L.down s) = (F.shift x L).down s :=
  (F.iso x).lat_down ..

def FlowStable (U : T.Sub) : Prop := ∀ x : ℝ, (F.act x).Carries U U

variable {U : T.Sub}

theorem flow_idx_shift_self (h : FlowStable F U) (x : ℝ) (L K : T.Lat) :
    U.idx (F.shift x L) (F.shift x K) = U.idx L K := by
  have hs : (F.iso x).sub U = U := (F.iso x).sub_eq (h x) (h (-x))
  simpa only [hs, Flow.shift] using (F.iso x).idx_sub U L K

theorem flow_idx_lattice (h : FlowStable F U) (x : ℝ) (L K : T.Lat) :
    U.idx L (F.shift x L) = U.idx K (F.shift x K) := by
  rw [← U.idx_add L K, ← U.idx_add K (F.shift x K) (F.shift x L),
    flow_idx_shift_self F h, U.idx_comm K L]
  ring

theorem flow_idx_shift (h : FlowStable F U) (x : ℝ) (L : T.Lat) :
    U.idx L (F.shift x L) = F.response U * x := by
  let f : ℝ →+ ℝ :=
    { toFun := fun t => U.idx 0 (F.shift t 0)
      map_zero' := by simp [flow_shift_zero, Sub.idx_self]
      map_add' := fun a b => by
        rw [← U.idx_add 0 (F.shift a 0), flow_shift_add, flow_idx_shift_self F h] }
  have hmono : Monotone f := by
    obtain ⟨K, hK⟩ := F.pos
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    change 0 ≤ U.idx 0 (F.shift (b - a) 0)
    rw [flow_idx_lattice F h (b - a) 0 K]
    exact U.idx_nonneg ((flow_shift_le F).mpr (hK (b - a) (sub_nonneg.mpr hab)))
  rw [flow_idx_lattice F h x L 0]
  exact linear_of_monotone_addHom f hmono x

theorem flow_idx_shift_one (h : FlowStable F U) (L : T.Lat) :
    U.idx L (F.shift 1 L) = F.response U :=
  (flow_idx_shift F h 1 L).trans (mul_one _)

end FlowLemmas

/-! ## 4. Board Tilt (`FoldedSq/Tilt.lean`) -/

section TiltLemmas

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable (P : Board D W s) (w : ℝ) (Sfin : Finset (ShaAvImpossibleV1.FinPlace D.K)) (d : ℝ)

open Classical in
def tiltBases (F : ℝ → (∀ u, (P.loc u).Lat → (P.loc u).Lat)) : P.Bases :=
  fun u => if u ∈ Sfin then F d u (P.base u) else P.base u

theorem tiltBases_fin (F : ℝ → (∀ u, (P.loc u).Lat → (P.loc u).Lat)) :
    ∀ᶠ u in cofinite, tiltBases P Sfin d F u = P.base u := by
  have h : ∀ᶠ u in cofinite, u ∉ Sfin := by simp
  exact h.mono fun u hu => by simp [tiltBases, hu]

abbrev tilt (F : ℝ → (∀ u, (P.loc u).Lat → (P.loc u).Lat)) : W.Bundle :=
  (P.can w).modify (tiltBases P Sfin d F) (tiltBases_fin P Sfin d F)

theorem deg_tilt (F : ℝ → (∀ u, (P.loc u).Lat → (P.loc u).Lat)) (X : P.obj.Cut) :
    (tilt P w Sfin d F).deg X = (P.can w).deg X +
      ↑(∑ u ∈ Sfin, scriptWt D u * (P.red u X).idx (F d u (P.base u)) (P.base u)) := by
  have h := WC.Bundle.deg_modify_sum_vc01 (P.can w) (tiltBases P Sfin d F) (tiltBases_fin P Sfin d F)
    Sfin (fun u hu => ite_eq_right hu) X
  refine h.trans ?_
  congr 2
  exact Finset.sum_congr rfl fun u hu => by
    have h1 : tiltBases P Sfin d F u = F d u (P.base u) := ite_eq_left hu
    rw [h1]; rfl

theorem price_tilt (F : ℝ → (∀ u, (P.loc u).Lat → (P.loc u).Lat))
    {X : P.obj.Cut} (hx : (P.can w).Good X) :
    (tilt P w Sfin d F).price X = (P.can w).price X +
      ∑ u ∈ Sfin, scriptWt D u * (P.red u X).idx (F d u (P.base u)) (P.base u) := by
  apply Bundle.price_eq
  rw [deg_tilt, hx.price, WithBot.coe_add]

end TiltLemmas

end Conjectures.Bsd.FsRebuildFixed.FsFlow

end

end FR03bFsFlow

section FR01eOpExtras

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/{Division,Block}.lean`).

Operator divisibility algebra (`integralAt_congr`, `integralAt_zero`, `integralAt_one`,
`IntegralAt.{add,neg,sub,mul}`, `divAt_congr`, `divAt_zero`, `divAt_zero_iff`,
`DivAt.{add,neg,sub,mul,mul_left,mul_right,qpow,qpow_mul,mono,integralAt}`),
and `opBlockExact` (`binary`, `pure`, `good`, `rat`, `cost`, `mul`, `idem`, `sum`).
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpExtras

open Classical
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Op
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.OpExt

/-! ## 1. Pay & Algebra Helpers for `opBlockExact` -/

private theorem opBlockExact_common_pay {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k)))
      (fv : ∀ k, (obj_single_tok S).choose_spec.choose (r k) → Fin N),
      ∀ i : Fin N,
        pay r.stage (fun k =>
          letI := dv k
          Matrix.diagonal (fun x => if fv k x = i then (1 : MonoidAlgebra K G) else 0)) =
        payload (opBlockExact (K := K) (G := G) b i) := by
  let pt := obj_single_tok S
  let st := pt.choose
  let α := pt.choose_spec.choose
  have hS : S.token = NSA.GermKit.g st α := pt.choose_spec.choose_spec
  have hH : (HFin (std N)).token = NSA.GermKit.g st (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS]; rfl
  have hF : (Arr S (HFin (std N))).token = NSA.GermKit.g st (fun k => α k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hS, hH]; rfl
  let pd := exists_pay ((tok_payload (HIdx.idxDec (I := S))).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pf := exists_pay ((tok_payload b).trans (hF.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let r1 := rd.comp rf
  refine ⟨r1, fun k => dv (rf k), fv, fun i => ?_⟩
  unfold opBlockExact
  exact (payload_fromPayload ..).symm

private theorem diag_coeff_zero_or_one {α K G : Type} [Field K] [Group G]
    (d : DecidableEq α) (p : α → Prop) [DecidablePred p] (x y : α) (gp : G) :
    ((@Matrix.diagonal α (MonoidAlgebra K G) d _ (fun a => if p a then 1 else 0)) x y).coeff gp = 0 ∨
    ((@Matrix.diagonal α (MonoidAlgebra K G) d _ (fun a => if p a then 1 else 0)) x y).coeff gp = 1 := by
  letI : DecidableEq α := d
  rw [Matrix.diagonal_apply]
  split_ifs with h1 h2
  · change (Finsupp.single (1 : G) (1 : K)) gp = 0 ∨ (Finsupp.single (1 : G) (1 : K)) gp = 1
    rw [Finsupp.single_apply]; split_ifs <;> simp
  · left; rfl
  · left; rfl

theorem binary_opBlockExact {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    Binary (opBlockExact (K := K) (G := G) b i) := by
  obtain ⟨r, dv, fv, hb⟩ := opBlockExact_common_pay (K := K) (G := G) b
  intro x y gp
  obtain ⟨qx, xv, hxv⟩ := elem_reidx_lift x r
  let r1 := r.comp qx
  obtain ⟨qy, yv, hyv⟩ := elem_reidx_lift y r1
  let r2 := r1.comp qy
  obtain ⟨jg, gv0, hgv0⟩ := hy_single_germ gp
  let jt := r2.stage.joint jg
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_left r2.stage jg)
  let qg := Reidx.grow (ShelfModel.Stage.le_joint_right r2.stage jg)
  let rt := r2.comp q2
  let qq := (qx.comp qy).comp q2
  have ha : pay rt.stage (fun k =>
      letI := dv (qq k)
      Matrix.diagonal (fun a => if fv (qq k) a = i then (1 : MonoidAlgebra K G) else 0)) =
      payload (opBlockExact (K := K) (G := G) b i) :=
    op_reidx_pay (hb i) qq
  have hi : pay rt.stage (fun k => xv (qy (q2 k))) = payload x :=
    (pay_reidx (qy.comp q2) xv).trans hxv
  have hj : pay rt.stage (fun k => yv (q2 k)) = payload y :=
    (pay_reidx q2 yv).trans hyv
  have hg : germ jt (fun k => gv0 (qg k)) = gp :=
    (germ_reidx qg gv0).trans hgv0
  have hc := op_coeff_eval (opBlockExact (K := K) (G := G) b i) x y gp ha hi hj hg
  let cfn (w : ShelfModel.Sample) : K :=
    (letI := dv (qq w);
      (Matrix.diagonal (fun a => if fv (qq w) a = i then (1 : MonoidAlgebra K G) else 0)
        (xv (qy (q2 w))) (yv (q2 w))).coeff (gv0 (qg w)))
  have hval : ∀ᶠ w in base jt, cfn w = 0 ∨ cfn w = 1 :=
    Filter.Eventually.of_forall fun w =>
      diag_coeff_zero_or_one (dv (qq w)) (fun a => fv (qq w) a = i) _ _ _
  have hsplit : (∀ᶠ w in base jt, cfn w = 0) ∨ (∀ᶠ w in base jt, cfn w = 1) := by
    have hu : {w | cfn w = 0} ∪ {w | cfn w = 1} ∈ (base jt : Filter _) := hval
    have hmem : {w | cfn w = 0} ∪ {w | cfn w = 1} ∈ (ShelfModel.uf.map (ShelfModel.trim jt) : Filter _) := hu
    exact Ultrafilter.union_mem_iff.mp hmem
  rcases hsplit with h0 | h1
  · left; rw [hc, hy_zero_eq, ← germ_const jt (0 : K)]; exact germ_eq.mpr h0
  · right; rw [hc, hy_one_eq, ← germ_const jt (1 : K)]; exact germ_eq.mpr h1

theorem pure_opBlockExact {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    Op.Pure (opBlockExact (K := K) (G := G) b i) := by
  obtain ⟨r, dv, fv, hb⟩ := opBlockExact_common_pay (K := K) (G := G) b
  refine (supported_iff_pay (hb i)).mpr (Filter.Eventually.of_forall fun w x y gp hne => ?_)
  let _ := dv w
  rw [Matrix.diagonal_apply] at hne
  split_ifs at hne with h1 h2
  · change (Finsupp.single (1 : G) (1 : K)) gp ≠ 0 at hne
    rw [Finsupp.single_apply] at hne
    by_cases hg : (1 : G) = gp
    · exact Set.mem_singleton_iff.mpr hg.symm
    · rw [ite_eq_right hg] at hne; exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne

theorem good_opBlockExact {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    [NumberField K] {n : Hy ℕ} {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    Op.Good n (opBlockExact (K := K) (G := G) b i) :=
  Binary.good (binary_opBlockExact b i) (Pure.supp (pure_opBlockExact b i))

theorem rat_opBlockExact {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    [NumberField K] {n : Hy ℕ} {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    Op.Rat n (opBlockExact (K := K) (G := G) b i) :=
  Good.rat (good_opBlockExact b i)

theorem cost_opBlockExact {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    [NumberField K] {n : Hy ℕ} {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    (opBlockExact (K := K) (G := G) b i).cost n = 0 :=
  Binary.cost_zero (binary_opBlockExact b i) n

private theorem diag_mul_diag_aux {α R : Type} [Semiring R] {N : ℕ}
    (hf : Fintype α) (hd1 hd2 : DecidableEq α) (f : α → Fin N) (i j : Fin N) :
    (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _)
      (@Matrix.diagonal α R hd1 _ (fun x => if f x = i then (1 : R) else 0))
      (@Matrix.diagonal α R hd2 _ (fun x => if f x = j then (1 : R) else 0))) =
    if i = j then @Matrix.diagonal α R hd1 _ (fun x => if f x = i then (1 : R) else 0) else 0 := by
  have heq : hd2 = hd1 := Subsingleton.elim _ _
  cases heq
  apply Matrix.ext; intro x y
  change (∑ l ∈ @Finset.univ α hf,
      (@Matrix.diagonal α R hd1 _ (fun a => if f a = i then (1 : R) else 0)) x l *
      (@Matrix.diagonal α R hd1 _ (fun a => if f a = j then (1 : R) else 0)) l y) = _
  letI : Fintype α := hf
  letI : DecidableEq α := hd1
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp only [Matrix.diagonal_apply_eq]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · rw [ite_eq_right hij, Matrix.zero_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hij
        · simp
        · simp
        · simp
    · intro l _ hlx
      rw [Matrix.diagonal_apply_ne _ hlx.symm, zero_mul]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · rw [Finset.sum_eq_zero]
    · split_ifs
      · exact (Matrix.diagonal_apply_ne _ hxy).symm
      · rfl
    · intro l _
      by_cases hxl : x = l
      · subst hxl; rw [Matrix.diagonal_apply_ne _ hxy, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hxl, zero_mul]

theorem opBlockExact_mul {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) (i j : Fin N) :
    opBlockExact (K := K) (G := G) b i * opBlockExact b j =
      if i = j then opBlockExact b i else 0 := by
  obtain ⟨r, dv, fv, hb⟩ := opBlockExact_common_pay (K := K) (G := G) b
  obtain ⟨qf, finv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dqv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have hmul := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd finv).trans hf) hd
    (op_reidx_pay (hb i) q) (op_reidx_pay (hb j) q)
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine op_eq_of_pay hmul (op_reidx_pay (hb i) q) (Filter.Eventually.of_forall fun k => ?_)
    have h1 := diag_mul_diag_aux (R := MonoidAlgebra K G) (finv (qd k)) (dv (q k)) (dv (q k)) (fv (q k)) i i
    rw [ite_eq_left rfl] at h1
    exact h1
  · rw [ite_eq_right hij]
    refine op_eq_of_pay hmul (op_zero_pay ((r.comp qf).comp qd)) (Filter.Eventually.of_forall fun k => ?_)
    have h1 := diag_mul_diag_aux (R := MonoidAlgebra K G) (finv (qd k)) (dv (q k)) (dv (q k)) (fv (q k)) i j
    rw [ite_eq_right hij] at h1
    exact h1

theorem opBlockExact_idem {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) :
    opBlockExact (K := K) (G := G) b i * opBlockExact b i = opBlockExact b i := by
  simpa using opBlockExact_mul (K := K) (G := G) b i i

theorem sum_opBlockExact {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) :
    ∑ i : Fin N, opBlockExact (K := K) (G := G) b i = 1 := by
  obtain ⟨r, dv, fv, hb⟩ := opBlockExact_common_pay (K := K) (G := G) b
  let av (l : Fin N) := fun k =>
    letI := dv k
    Matrix.diagonal (fun x => if fv k x = l then (1 : MonoidAlgebra K G) else 0)
  have hsum : ∀ s : Finset (Fin N),
      pay r.stage (fun k => ∑ i ∈ s, av i k) =
        payload (∑ i ∈ s, opBlockExact (K := K) (G := G) b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (pay_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)).trans (op_zero_pay r)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (pay_eq.mpr (Filter.Eventually.of_forall fun k => by rw [Finset.sum_insert ha])).trans
        (op_add_pay (hb a) ih)
  obtain ⟨qd, dqv, hd⟩ := deceq_reidx_lift r
  have hsum_q := op_reidx_pay (hsum Finset.univ) qd
  have hone := op_one_pay (K := K) (G := G) (r := r.comp qd) hd
  refine op_eq_of_pay hsum_q hone (Filter.Eventually.of_forall fun k => ?_)
  have hdeq : dv (qd k) = dqv k := Subsingleton.elim _ _
  apply Matrix.ext; intro x y
  rw [Matrix.sum_apply]
  change (∑ i : Fin N, (letI := dv (qd k);
      Matrix.diagonal (fun a => if fv (qd k) a = i then (1 : MonoidAlgebra K G) else 0)) x y) =
    (letI := dqv k; (1 : Matrix _ _ (MonoidAlgebra K G)) x y)
  rw [hdeq]
  letI := dqv k
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-! ## 2. IntegralAt & Divisibility (`Op/Division.lean`) -/

section Division

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {n : Hy ℕ} {p : Nat.Primes} {v w : FinEmb K p} {d e : ℝ}
variable {A B : Op S K G}

private theorem val_add_le {a b : K} (ha : ‖v a‖ ≤ 1) (hb : ‖v b‖ ≤ 1) : ‖v (a + b)‖ ≤ 1 := by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max (v a) (v b)).trans (max_le ha hb)

private theorem val_neg_le {a : K} (ha : ‖v a‖ ≤ 1) : ‖v (-a)‖ ≤ 1 := by
  rw [map_neg, norm_neg]; exact ha

private theorem val_mul_le {a b : K} (ha : ‖v a‖ ≤ 1) (hb : ‖v b‖ ≤ 1) : ‖v (a * b)‖ ≤ 1 := by
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

private theorem val_sum_le {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, ‖v (f i)‖ ≤ 1) : ‖v (∑ i ∈ s, f i)‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha]
    exact val_add_le hf.1 (ih hf.2)

theorem integralAt_congr (h : A.IntegralAt v) (he : VPlace.mk v = VPlace.mk w) :
    A.IntegralAt w := by
  have heq : ∀ x : K, ‖v x‖ = ‖w x‖ := fun x => congrFun (Quotient.exact he) x
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine (integralAt_iff_pay ha).mpr (((integralAt_iff_pay ha).mp h).mono fun k hk i j g => ?_)
  rw [← heq]; exact hk i j g

theorem integralAt_zero : (0 : Op S K G).IntegralAt v :=
  (integralAt_iff_pay (op_zero_pay (Reidx.grow (le_refl (obj_single_tok S).choose)))).mpr
    (Filter.Eventually.of_forall fun _ _ _ _ => by simp)

private theorem mat_one_coeff_norm_le_one {α : Type} (v : FinEmb K p)
    (d : DecidableEq α) (a b : α) (g : G) :
    letI := d
    ‖v (((1 : Matrix α α (MonoidAlgebra K G)) a b).coeff g)‖ ≤ 1 := by
  letI : DecidableEq α := d
  rw [Matrix.one_apply]
  split_ifs with hij
  · change ‖v ((Finsupp.single (1 : G) (1 : K)) g)‖ ≤ 1
    rw [Finsupp.single_apply]; split_ifs <;> simp
  · simp

theorem integralAt_one : (1 : Op S K G).IntegralAt v := by
  let r0 : Reidx (obj_single_tok S).choose := Reidx.grow le_rfl
  obtain ⟨r, dv, hd⟩ := deceq_reidx_lift r0
  refine (integralAt_iff_pay (op_one_pay (K := K) (G := G) (r := r0.comp r) hd)).mpr
    (Filter.Eventually.of_forall fun k i j g => mat_one_coeff_norm_le_one v (dv k) i j g)

theorem IntegralAt.add (h : A.IntegralAt v) (k : B.IntegralAt v) : (A + B).IntegralAt v := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  refine (integralAt_iff_pay (op_add_pay ha hb)).mpr ?_
  filter_upwards [(integralAt_iff_pay ha).mp h, (integralAt_iff_pay hb).mp k] with w ha' hb' i j g
  exact val_add_le (ha' i j g) (hb' i j g)

theorem IntegralAt.neg (h : A.IntegralAt v) : (-A).IntegralAt v := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine (integralAt_iff_pay (op_neg_pay ha)).mpr ?_
  filter_upwards [(integralAt_iff_pay ha).mp h] with w hw i j g
  exact val_neg_le (hw i j g)

theorem IntegralAt.sub (h : A.IntegralAt v) (k : B.IntegralAt v) : (A - B).IntegralAt v := by
  rw [sub_eq_add_neg]; exact IntegralAt.add h (IntegralAt.neg k)

private theorem mul_mem_val_aux {I : Type} (hf : Fintype I) (v : FinEmb K p)
    (A B : Matrix I I (MonoidAlgebra K G))
    (h : ∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1) (k : ∀ i j g, ‖v ((B i j).coeff g)‖ ≤ 1) :
    ∀ i j g, ‖v (((@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _) A B) i j).coeff g)‖ ≤ 1 := by
  let _ := hf
  intro i j g
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine val_sum_le _ _ fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact val_sum_le _ _ fun _ _ => val_mul_le (h ..) (k ..)

theorem IntegralAt.mul (h : A.IntegralAt v) (k : B.IntegralAt v) : (A * B).IntegralAt v := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hmul := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd fv).trans hf) hd ha' hb'
  refine (integralAt_iff_pay hmul).mpr ?_
  filter_upwards [(integralAt_iff_pay ha').mp h, (integralAt_iff_pay hb').mp k] with w ha'w hb'w
  exact mul_mem_val_aux (fv (qd w)) v (av (q w)) (bv (q w)) ha'w hb'w

variable [NumberField K]

private theorem norm_nat_le_one_ultrametric {F : Type*} [NormedField F] [IsUltrametricDist F] (m : ℕ) :
    ‖(m : F)‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max (m : F) 1).trans (max_le ih (by simp))

theorem integralAt_qpow_nonneg [Fits S n] {d : ℝ} (hd : 0 ≤ d) :
    (qpow (S := S) (K := K) (G := G) n p d).IntegralAt v := by
  have hn := Fits.large (S := S) (n := n)
  have hk := qExponent_nonneg hn p hd
  obtain ⟨j, kv, hkv⟩ := hy_single_germ (qExponent n p d)
  have hk_ev : ∀ᶠ w in base j, 0 ≤ kv w := by
    rw [← hkv, hy_zero_eq, ← germ_const j (0 : ℤ)] at hk
    exact (hyPred₂_iff (· ≤ ·)).mp hk
  have hxs : qScalar (K := K) n p d = germ j (fun w => (p.val : K) ^ kv w) := by
    unfold qScalar
    rw [← hkv, show std p.val = germ j (fun _ => p.val) from (germ_const j p.val).symm, hyMap₂_germ]
  obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) (qScalar (K := K) n p d)
  refine (integralAt_iff_pay hs).mpr ?_
  let jt := r.stage.joint j
  let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left r.stage j)
  let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right r.stage j)
  have hxe : ∀ᶠ w in base jt, xv (q1 w) = (p.val : K) ^ kv (q2 w) :=
    germ_eq.mp ((germ_reidx q1 xv).trans (hxv.trans (hxs.trans (germ_reidx q2 _).symm)))
  have hke' : ∀ᶠ w in base jt, 0 ≤ kv (q2 w) :=
    (q2.eqv.and hk_ev).mono fun w hw => by
      dsimp only [Function.comp_apply] at hw
      change 0 ≤ kv (q2 (ShelfModel.trim jt w))
      have h1 : q2 (ShelfModel.trim jt w) = ShelfModel.trim j w := hw.1
      rw [h1]; exact hw.2
  have hgood : ∀ᶠ w in base jt, ‖v (xv (q1 w))‖ ≤ 1 := by
    filter_upwards [hxe, hke'] with w hxw hkw
    rw [hxw, ← Int.toNat_of_nonneg hkw, zpow_natCast, map_pow, norm_pow, map_natCast]
    exact pow_le_one₀ (norm_nonneg _) (norm_nat_le_one_ultrametric (F := _) p.val)
  have hgood_r : ∀ᶠ w in base r.stage, ‖v (xv w)‖ ≤ 1 := by
    by_contra hno
    have hbad : ∀ᶠ w in base r.stage, ¬ (‖v (xv w)‖ ≤ 1) := by
      have hu : {w | ‖v (xv w)‖ ≤ 1} ∪ {w | ¬ (‖v (xv w)‖ ≤ 1)} ∈ (ShelfModel.uf.map (ShelfModel.trim r.stage) : Filter _) :=
        Filter.Eventually.of_forall fun _ => Classical.em _
      rcases Ultrafilter.union_mem_iff.mp hu with h | h
      · exact absurd h hno
      · exact h
    have hbad_jt : ∀ᶠ w in base jt, ¬ (‖v (xv (q1 w))‖ ≤ 1) :=
      (q1.eqv.and hbad).mono fun w hw => by
        dsimp only [Function.comp_apply] at hw
        change ¬ (‖v (xv (q1 (ShelfModel.trim jt w)))‖ ≤ 1)
        have h1 : q1 (ShelfModel.trim jt w) = ShelfModel.trim r.stage w := hw.1
        rw [h1]; exact hw.2
    exact absurd (hgood.and hbad_jt).exists fun ⟨_, ha, hb⟩ => hb ha
  filter_upwards [hgood_r] with w hw i' j' g'
  let _ := dv w
  rw [Matrix.diagonal_apply]
  split_ifs with hij
  · change ‖v ((Finsupp.single (1 : G) (xv w)) g')‖ ≤ 1
    rw [Finsupp.single_apply]
    by_cases hg : (1 : G) = g'
    · rw [ite_eq_left hg]; exact hw
    · rw [ite_eq_right hg]; simp
  · simp

theorem divAt_congr (h : Op.DivAt n v d A) (he : VPlace.mk v = VPlace.mk w) :
    Op.DivAt n w d A :=
  integralAt_congr h he

theorem divAt_zero : Op.DivAt n v d (0 : Op S K G) := by
  show Op.IntegralAt v (qpow n p (-d) * 0)
  rw [mul_zero]; exact integralAt_zero

theorem divAt_zero_iff : Op.DivAt n v 0 A ↔ Op.IntegralAt v A := by
  show Op.IntegralAt v (qpow n p (-0) * A) ↔ Op.IntegralAt v A
  rw [neg_zero, qpow_zero, one_mul]

theorem DivAt.add (h : Op.DivAt n v d A) (k : Op.DivAt n v d B) :
    Op.DivAt n v d (A + B) := by
  rw [Op.DivAt, mul_add]; exact IntegralAt.add h k

theorem DivAt.neg (h : Op.DivAt n v d A) : Op.DivAt n v d (-A) := by
  rw [Op.DivAt, mul_neg]; exact IntegralAt.neg h

theorem DivAt.sub (h : Op.DivAt n v d A) (k : Op.DivAt n v d B) :
    Op.DivAt n v d (A - B) := by
  rw [Op.DivAt, mul_sub]; exact IntegralAt.sub h k

theorem DivAt.mul (h : Op.DivAt n v d A) (k : Op.DivAt n v e B) :
    Op.DivAt n v (d + e) (A * B) := by
  have heq : qpow (S := S) (K := K) (G := G) n p (-(d + e)) * (A * B) =
      (qpow n p (-d) * A) * (qpow n p (-e) * B) := by
    rw [neg_add, qpow_add, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (qpow n p (-e)) A B]
    have hc : qpow (S := S) (K := K) (G := G) n p (-e) * A = A * qpow n p (-e) :=
      (scalar_commute (qScalar n p (-e)) A).eq
    rw [hc, mul_assoc]
  show Op.IntegralAt v (qpow n p (-(d + e)) * (A * B))
  rw [heq]
  exact IntegralAt.mul h k

theorem DivAt.mul_left (h : Op.DivAt n v d B) (k : A.IntegralAt v) :
    Op.DivAt n v d (A * B) := by
  have h0 : Op.DivAt n v 0 A := divAt_zero_iff.mpr k
  simpa [zero_add] using DivAt.mul h0 h

theorem DivAt.mul_right (h : Op.DivAt n v d A) (k : B.IntegralAt v) :
    Op.DivAt n v d (A * B) := by
  have h0 : Op.DivAt n v 0 B := divAt_zero_iff.mpr k
  simpa [add_zero] using DivAt.mul h h0

theorem divAt_qpow : Op.DivAt n v d (qpow (S := S) (K := K) (G := G) n p d) := by
  show Op.IntegralAt v (qpow n p (-d) * qpow n p d)
  rw [qpow_neg_mul]
  exact integralAt_one

theorem divAt_qpow_mul :
    Op.DivAt n v d (qpow n p e * A) ↔ Op.DivAt n v (d - e) A := by
  show Op.IntegralAt v (qpow n p (-d) * (qpow n p e * A)) ↔
    Op.IntegralAt v (qpow n p (-(d - e)) * A)
  rw [← mul_assoc, ← qpow_add, show -d + e = -(d - e) by ring]

theorem DivAt.mono [Fits S n] (h : Op.DivAt n v d A) (he : e ≤ d) :
    Op.DivAt n v e A := by
  show Op.IntegralAt v (qpow n p (-e) * A)
  rw [show -e = (d - e) + (-d) by ring, qpow_add, mul_assoc]
  exact IntegralAt.mul (integralAt_qpow_nonneg (sub_nonneg.mpr he)) h

theorem DivAt.integralAt [Fits S n] (h : Op.DivAt n v d A) (hd : 0 ≤ d) :
    A.IntegralAt v :=
  divAt_zero_iff.mp (DivAt.mono h hd)

end Division

end Conjectures.Bsd.FsRebuildFixed.OpExtras

end

end FR01eOpExtras
