import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC04ViaComplete
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0aContinuity
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse05

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Coarse arena module 06/06: concatenation of the rebuild chain parts
   FR08ePortalSection, FR08fRebuildComplete. -/

section FR08ePortalSection

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
ShaFiniteness/Rebuild/{Portal,Shadow,Section} and Via/Complete.
-/
noncomputable section
namespace Conjectures.Bsd.ShaOpsSweetspotV2.PackFull

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaInitialV2.W7b
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.PackGrade
open Conjectures.Bsd.FsRebuildFixed.PackImage

variable {D : Script}

open Conjectures.Bsd.ShaOpsSweetspotV2.BinFull (BranchMaps)
theorem create_with_branches {I : Type} {sc : ScoreScale I} {A : I → CabinetFull D} {M : Menu}
    (hs : sc.Free) (f : FitsCabinet sc A M)
    (ha : ∀ i t, BranchMaps ((A i).slot (requestAt f.sub t i))) :
    ∃ S : SquareFull D, S.menu = M ∧ Nonempty (CabinetPortal sc A S) ∧
      ∀ t, BranchMaps (S.slot t) := by
  obtain ⟨R, hR, ⟨P⟩⟩ := WCPortal.create sc hs (fun i => (A i).W) (script_wt_pos D)
    ⟨_, fit_fits_V f 0⟩
  obtain ⟨L⟩ := via_has_receive P f
  refine ⟨L.square, rfl, ⟨{
    sub := f.sub
    cold := P.cold
    vLink := L.v
    sLink := L.c
    map_ev _ _ := rfl
    map_send _ _ _ := rfl
    map_act _ _ := rfl
    map_res _ _ := rfl
    neutral w _ := (P.pass (L.ready w)).neutral (fun i => (A i).neutral w)
    cal t := (L.slot t).cal
    fee_le := L.fee_le
  }⟩, ?_⟩
  intro t
  change BranchMaps (L.slot t).plate
  exact {
    enf_maps h u hi := ((L.slot t).maps u h).sends ((L.slot t).join_enf u)
      ((L.slot t).join_enf u) (.of_forall fun i => (ha i t).enf_maps h u hi)
    base_maps h u hi hb := ((L.slot t).maps u h).sends ((L.slot t).join u)
      ((L.slot t).join u) (.of_forall fun i => (ha i t).base_maps h u hi hb)
  }


open Conjectures.Bsd.FsRebuildFixed.BinStock
open Conjectures.Bsd.FsRebuildFixed.OpRename
open StagePortal
variable [TapeTheoryFull] (P : PackFull D)

structure Racks where
  rack (i : P.I) : BinFull.Rack (resp P i)
  affordable (i : P.I) : (rack i).Affordable

variable {P} (R : Racks P)

abbrev cabinets (R : Racks P) (i : P.I) := (R.rack i).cabinet
abbrev Portal (R : Racks P) (S : SquareFull D) := CabinetPortal (scale P) (cabinets R) S

theorem sum_le_credit (f : Fee D) (n : ℕ) :
    (letI := P.finite n; ∑ j : P.J n, (cabinets R ⟨n,j⟩).fee f) ≤ P.credits f n := by
  letI := P.finite n
  exact Finset.sum_le_sum fun j _ => (R.rack ⟨n,j⟩).fee_le_credit (R.affordable _) f

theorem bounded_fee {f : Fee D} {C : ℝ} (h : ∀ᶠ n in ultra, P.credits f n ≤ C) :
    (scale P).Bound (fun i => (cabinets R i).fee f) := by
  have k := Bound.neg (scale P) (Reads.bound (scale P)
    (Reads.const_mul (scale P) (reads_mesh P) f.slot.nu))
  refine bound_of_upper P k ?_ (h.mono fun n hn => (sum_le_credit R f n).trans hn)
  intro i
  exact le_trans (le_of_eq (by ring)) ((R.rack i).fee_lb f)

variable {M : Menu} {S : SquareFull D}
theorem Fits.cabinets (h : P.Fits M) : FitsCabinet (scale P) (cabinets R) M where
  sub i := h.sub i.1
  reads_V w := by
    rw [← count_nil P w]
    exact reads_congr (valid_reads_hi (pack_valid_nil P) w) fun i => (vol_stock (P.b i) w).symm
  reads_slot t := by
    have e := Reads.const_mul (scale P) (reads_mass P) t.val.width
    rw [mul_one] at e
    exact reads_congr e fun i => ((P.b i).span_vol ⟨_, h.sub i.1 t.prop⟩).symm
  fee_bound t := by
    obtain ⟨_,k⟩ := h.bound t
    exact Bound.congr (scale P) (bounded_fee R k) fun i =>
      cabinet_fee_ordinary (PackFull.cabinets R i) ⟨_, h.sub i.1 t.prop⟩
  surj t := ⟨t.val.width + 1, (fine_mesh P one_pos).mono fun i hi =>
    (P.b i).surj ⟨_, h.sub i.1 t.prop⟩ (add_le_add le_rfl hi)⟩

namespace Portal
variable {R} (T : Portal R S)
include T in
theorem budget {f : Fee D} (h : f.Valid S.menu) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in ultra, P.m * S.fee f ≤ P.credits f n + ε := by
  by_contra hn
  have k : ∀ᶠ n in ultra, P.credits f n ≤ P.m * S.fee f - ε := by
    have he : ∀ᶠ n in ultra, ¬ P.m * S.fee f ≤ P.credits f n + ε :=
      (hyperfilter ℕ).compl_mem_iff_notMem.mpr hn
    exact he.mono fun n hh => le_sub_iff_add_le.mpr (not_le.mp hh).le
  obtain ⟨a, ha⟩ := Bound.reads (scale P) (bounded_fee R k)
  have it := le_of_tendsto ((reads_iff P _ _).mp ha)
    (k.mono fun n hh => (sum_le_credit R f n).trans hh)
  exact (sub_lt_self _ hε).not_ge ((mul_le_mul_of_nonneg_left (T.fee_le h ha) P.pos.le).trans it)

variable {X Y : P.Cuts} (s : S.menu)
abbrev stamp (i : P.I) := requestAt T.sub s i
def view (X : P.Cuts) : (S.slot s).obj.Cut :=
  (T.sLink s).cut fun i => (P.b i).view (stamp T s i) (X i)

theorem view_lo : view T s P.lo = ⊥ := by
  rw [view, ← (T.sLink s).cut_bot]
  exact congrArg _ (funext fun i => (P.b i).view_lo (stamp T s i))

theorem view_hi : view T s P.hi = ⊤ := by
  rw [view, ← (T.sLink s).cut_top]
  exact congrArg _ (funext fun i => (P.b i).view_hi (stamp T s i))

theorem view_grade (hx : P.Good X) (hy : P.Good Y) {f : D.R} (hf : Op.Good D.n f) :
    view T s (ker P f X Y) = view T s X ⊓ ((S.slot s).vert f).comap (view T s Y) ∧
    view T s (img P f X Y) = ((S.slot s).vert f).map (view T s X) ⊔ view T s Y := by
  unfold view BAction.vert
  erw [← T.map_act, ← Link.cut_comap, ← Link.cut_map, ← Link.cut_inf, ← Link.cut_sup]
  have g i := BinFull.Respects.view_grade (stamp T s i) (resp P i) (hx i) (hy i) (OpExt.Good.rat hf)
  exact ⟨congrArg _ (funext fun i => (g i).1), congrArg _ (funext fun i => (g i).2)⟩

theorem branch_view (σ) (X : P.Cuts) :
    (S.slot s).branch σ (view T s X) = (T.sLink s).cut (fun i =>
      ((resp P i).action (stamp T s i)).branch σ ((P.b i).view (stamp T s i) (X i))) := by
  erw [BAction.branch, BAction.pr, view, ← T.map_act, ← Link.cut_map]
  rfl

theorem split_view (hx : P.Good X) : (S.slot s).Split (view T s X) := by
  intro σ
  rw [branch_view]
  exact Link.cut_mono _ fun i => BinFull.Respects.split_view (stamp T s i) (resp P i) (hx i) σ

theorem cal_branch (σ) (hx : P.Good X) :
    (S.slot s).Cal ((S.slot s).branch σ (view T s X)) := by
  rw [branch_view]
  apply T.cal
  exact Eventually.of_forall fun i => BinFull.Respects.cal_branch (stamp T s i) (resp P i) σ (hx i)

theorem len_branch (σ) (hx : P.Good X) :
    len ((S.slot s).branch σ (view T s X)) = s.val.width / Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D * length P X := by
  rw [branch_view]
  apply reads_unique ((T.sLink s).reads_len _)
  exact reads_congr (Reads.const_mul (scale P) (good_rank hx) _) fun i =>
    (BinFull.Respects.len_branch (stamp T s i) (resp P i) σ (hx i)).symm


def sect (B : P.Hist) (X : P.Cuts) : S.Sections := fun w =>
  (T.vLink w).cut fun i => BinStock.sect (P.b i) (P.run B i) (X i) w

variable {B : P.Hist} {f : D.R}
theorem count (k : P.Valid B) (hx : P.Bounded X) (w) :
    len (sect T B X w) = PackLimitsFull.count P B X w :=
  reads_unique ((T.vLink w).reads_len _) (reads_congr (valid_reads k (bounded_good hx) w)
    fun i => (valid_len_sect (pack_valid_run P k i) (hx.fine i) w).symm)

theorem neutral_sect (k : P.Valid B) (hx : P.Bounded X) (w : ℝ) :
    (S.V w).Neutral (sect T B X w) :=
  T.neutral w _ (Eventually.of_forall fun i =>
    valid_neutral_sect (pack_valid_run P k i) (hx.fine i) w)

theorem inside (B : P.Hist) (hx : P.Good X) : sect T B X ≤ sect T B P.hi :=
  fun w => Link.cut_mono _ fun i => sect_mono (P.b i) _ (hx i).hi w

theorem ev (k : P.Valid B) (hx : P.Bounded X) (w : ℝ) :
    (S.ev s w).map (sect T B X w) ≤ view T s X := by
  erw [← T.map_ev, sect, ← Link.cut_map]
  exact Link.cut_mono _ fun i =>
    BinFull.ev_sect (stamp T s i) (pack_valid_run P k i) (hx.fine i) w

theorem kernel (k : P.Valid B) (w : ℝ) :
    len (sect T B P.hi w ⊓ (S.ev s w).ker) = len (sect T B P.hi (w - s.val.width)) := by
  unfold sect
  erw [← T.map_ev, ← Link.cut_ker, ← Link.cut_inf]
  refine reads_unique ((T.vLink w).reads_len _)
    (reads_congr ((T.vLink (w - s.val.width)).reads_len _) ?_)
  exact fun i => (BinFull.kernel (stamp T s i) (pack_valid_run P k i) w).symm

theorem send_scalar (hs : OpScalar f) (v w : ℝ) :
    S.send f v w = (T.vLink v).map (T.vLink w) (fun i => (P.b i).send f v w) := by
  rw [← T.map_send]
  apply congrArg
  funext i
  change (P.b i).send (opRename P.e f) v w = _
  obtain ⟨x,rfl⟩ := hs
  rw [opRename_scalar]

theorem modules (k : P.Valid B) (hx : P.Bounded X) : S.Module (sect T B X) := by
  intro f hf hs v w hw
  unfold sect
  erw [send_scalar T hs, ← Link.cut_map]
  exact Link.cut_mono _ fun i => BinFull.scalar (pack_valid_run P k i) (hx.fine i) hf hs hw

theorem closed (k : P.Valid B) : S.PrefixClosed (sect T B P.hi) := by
  intro v w hw
  unfold sect
  erw [send_scalar T (ShowCurtain.script_scalar_one D), ← Link.cut_comap]
  exact congrArg _ (funext fun i => BinFull.closed (pack_valid_run P k i) (fine_high _) hw)

theorem reflect (k : P.Valid B) (hx : P.Bounded X) (hf : Op.Good D.n f) (hs : OpScalar f)
    (hne : f ≠ 0) {v w} (hw : v + Op.cost D.n f ≤ w) :
    sect T B P.hi v ⊓ (S.send f v w).comap (sect T B X w) = sect T B X v := by
  unfold sect
  erw [send_scalar T hs, ← Link.cut_comap, ← Link.cut_inf]
  exact congrArg _ (funext fun i =>
    BinFull.reflect (pack_valid_run P k i) (hx.fine i) hf hs hne hw)

variable {m : Move D.K P.Cuts}
theorem anchor (k : P.Valid (m :: B)) : sect T B m.X ≤ sect T (m :: B) P.hi :=
  fun w => Link.cut_mono _ fun i => valid_anchor (m := ⟨m.v,m.d,m.nonneg,m.X i⟩)
    (B := P.run B i) (b := P.b i) (pack_valid_run P k i) w

theorem clear (k : P.Valid (m :: B)) (hf : Op.Good D.n f) (hs : OpScalar f)
    (hd : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) (hc : Op.cost D.n f ≤ moveWtCost m) (w : ℝ) :
    (S.send f (w - moveWtCost m) w).map (sect T B P.hi (w - moveWtCost m)) ≤
      sect T (m :: B) P.hi w := by
  unfold sect
  erw [send_scalar T hs, ← Link.cut_map]
  exact Link.cut_mono _ fun i =>
    BinFull.clear (m := ⟨m.v,m.d,m.nonneg,m.X i⟩) (B := P.run B i) (b := P.b i)
      (pack_valid_run P k i) hf hs hd (by linarith)

def image : Image P S where
  slot := view T
  lower := view_lo T
  upper := view_hi T
  grade s := view_grade T s
  split s := split_view T s
  branch s σ := len_branch T s σ
  cal s σ _ hx := cal_branch T s σ (bounded_good hx)
  sect := sect T
  count k := count T k
  modules k := modules T k
  neutral k := neutral_sect T k
  inside _ _ hx := inside T _ (bounded_good hx)
  ev k _ hx s := ev T s k hx
  kernel k s := kernel T s k
  closed k := closed T k
  reflect k _ hx := reflect T k hx
  anchor := anchor T
  clear k _ hf hs _ hd hc := clear T k hf hs hd hc

end Portal

end Conjectures.Bsd.ShaOpsSweetspotV2.PackFull

end

end FR08ePortalSection

section FR08fRebuildComplete

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/{Core.lean, Dense.lean, Tape/Regular.lean, Rebuild/Fold.lean}`).

Witness-preserving version of FR08dFold. Its original private lemmas are kept
here so the dependency graph uses one copy of the fold. The new finish_over
records the underlying square, which is needed for local lattice transport.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.PackFold

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.PackScale
open Conjectures.Bsd.FsRebuildFixed.PackLimitsFull
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.FsRebuildFixed.PackGrade
open Conjectures.Bsd.FsRebuildFixed.PackImage
open Conjectures.Bsd.FsRebuildFixed.PackIdentify
open Conjectures.Bsd.FsRebuildFixed.OpClear

/-! ## 1. Regular Delays & History Approximation (`Tape/Regular.lean`) -/

section Regular
variable {D : Script} {S : SquareFull D} (t : TapeFull S)

private def TapeRegular (B : t.Hist) (s : ℝ) : Prop := ContinuousAt (t.hn B) s

private structure TapeApprox (B : t.Hist) {ι : Type*} (f : ι → t.Cut → t.Cut) (l : Filter ι) : Prop where
  adm : B.On t.Adm
  adm' (i) : (B.instCut (f i)).On t.Adm
  limit : B.On fun X => Tendsto (fun i => f i X) l (𝓝 X)

private theorem on_instCut_iff {D : Script} {A B : Type*} (f : A → B)
    (P : B → Prop) (H : History D.K A) :
    (H.instCut f).On P ↔ H.On (fun X => P (f X)) := by
  constructor
  · intro h m hm
    exact h { v := m.v, d := m.d, nonneg := m.nonneg, X := f m.X }
      (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · intro h m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    exact h m0 hm0

private theorem at_instCut_iff {D : Script} {A B : Type*} (f : A → B)
    (P : AllVPlace D.K → Prop) (H : History D.K A) :
    (H.instCut f).At P ↔ H.At (fun v => P v) := by
  constructor
  · intro h m hm
    exact h { v := m.v, d := m.d, nonneg := m.nonneg, X := f m.X }
      (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · intro h m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    exact h m0 hm0

private theorem exists_approx {B : t.Hist} {P : t.Cut → Prop} (hp : ∀ X, P X → t.Adm X)
    (hB : B.On fun X => X ∈ closure {Y | P Y}) :
    ∃ f : ℕ → t.Cut → t.Cut, TapeApprox t B f atTop ∧ ∀ i, (B.instCut (f i)).On P := by
  classical
  have all : ∀ X : t.Cut, ∃ g : ℕ → t.Cut, X ∈ closure {Y | P Y} →
      (∀ i, P (g i)) ∧ Tendsto g atTop (𝓝 X) := fun X => by
    by_cases hx : X ∈ closure {Y | P Y}
    · obtain ⟨g, hg⟩ := mem_closure_iff_seq_limit.mp hx
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => X, fun h => (hx h).elim⟩
  choose g hg using all
  have him : ∀ i, (B.instCut fun X => g X i).On P := fun i =>
    (on_instCut_iff _ _ _).mpr fun m hm => (hg m.X (hB m hm)).1 i
  exact ⟨fun i X => g X i,
    ⟨fun m hm => closure_minimal (fun X => hp X) isClosed_closure (hB m hm),
     fun i m hm => hp _ (him i m hm),
     fun m hm => (hg m.X (hB m hm)).2⟩,
    him⟩

private theorem delay_gap_le (hV : t.Valid) (B : t.Hist) {X Y : t.Cut}
    (hx : t.Small X) (hy : t.Small Y) (a b : ℝ) :
    (b - a) * gap X Y ≤
      (len (t.sol B a) - (t.deg B X + a * len X)) +
        (len (t.sol B b) - (t.deg B Y + b * len Y)) := by
  have hd := hV.delay_good B
  have h1 := hd.bound (hd.inf hx hy) a
  have h2 := hd.bound (hd.sup hx hy) b
  have hs := hd.super hx hy
  change (b - a) * (len X - len (X ⊓ Y)) ≤ _
  have hm := Hom.len_grade (1 : Hom t.Reg t.Reg) X Y
  rw [show Hom.comap (1 : Hom t.Reg t.Reg) Y = Y from Cut.ext fun _ => Iff.rfl,
      show Hom.map (1 : Hom t.Reg t.Reg) X = X from
        Cut.ext fun x => ⟨fun ⟨y, hy', e⟩ => e ▸ hy', fun hx' => ⟨x, hx', rfl⟩⟩] at hm
  have h1' : t.deg B (X ⊓ Y) + a * len (X ⊓ Y) ≤ len (t.sol B a) := h1
  have h2' : t.deg B (X ⊔ Y) + b * len (X ⊔ Y) ≤ len (t.sol B b) := h2
  have hs' : t.deg B X + t.deg B Y ≤ t.deg B (X ⊓ Y) + t.deg B (X ⊔ Y) := hs
  have hmul : (b - a) * (len X - len (X ⊓ Y)) = b * (len X - len (X ⊓ Y)) - a * (len X - len (X ⊓ Y)) := by ring
  have hlen_eq : len (X ⊔ Y) = len X + len Y - len (X ⊓ Y) := by linarith [hm]
  have hX := hd.bound hx a
  have hY := hd.bound hy b
  -- Use `delay_gap_le` directly from `hd.bound` on `X ⊓ Y` and `X ⊔ Y` with `b ≥ a`:
  -- `(b - a) * (len X - len (X ⊓ Y))` needs `hX_b` or `hY_a`!
  -- Actually `gap X Y = len X - len (X ⊓ Y) = len (X ⊔ Y) - len Y`!
  have hg_sub : (b - a) * (len X - len (X ⊓ Y)) =
      (len (t.sol B a) - (t.deg B X + a * len X)) +
        (len (t.sol B b) - (t.deg B Y + b * len Y)) -
      ((len (t.sol B a) - (t.deg B (X ⊓ Y) + a * len (X ⊓ Y))) +
        (len (t.sol B b) - (t.deg B (X ⊔ Y) + b * len (X ⊔ Y))) +
        (t.deg B (X ⊓ Y) + t.deg B (X ⊔ Y) - t.deg B X - t.deg B Y)) := by
    rw [hlen_eq]; ring
  nlinarith [h1', h2', hs', hg_sub]

private theorem exists_regular_chain (hV : t.Valid) (B : t.Hist) (s : ℝ) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[>] s) ∧ (∀ n, s < v n) ∧ ∀ n, TapeRegular t B (v n) := by
  have hmono_hn : Monotone (t.hn B) := tape_hn_mono t hV B
  have hmono_len : Monotone (fun r => len (t.hn B r)) := fun x y hxy => len_mono (hmono_hn hxy)
  have hsub : {r | ¬ TapeRegular t B r} ⊆ {r | ¬ ContinuousAt (fun x => len (t.hn B x)) r} := by
    intro r hr hc
    apply hr
    rw [TapeRegular, Metric.continuousAt_iff]
    rw [Metric.continuousAt_iff] at hc
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hc ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hdx := h hx
    rw [Real.dist_eq] at hdx
    rcases le_total x r with hle | hle
    · rw [dist_rank_of_le (hmono_hn hle)]
      have h0 : len (t.hn B x) - len (t.hn B r) ≤ 0 := sub_nonpos.mpr (hmono_len hle)
      rwa [abs_of_nonpos h0, neg_sub] at hdx
    · rw [dist_comm, dist_rank_of_le (hmono_hn hle)]
      have h0 : 0 ≤ len (t.hn B x) - len (t.hn B r) := sub_nonneg.mpr (hmono_len hle)
      rwa [abs_of_nonneg h0] at hdx
  have hc : {r | ¬ TapeRegular t B r}.Countable :=
    hmono_len.countable_not_continuousAt.mono hsub
  have hd : Dense {r | TapeRegular t B r} := by
    simpa only [Set.compl_ofPred, not_not] using hc.dense_compl ℝ
  have h : Set.Ioi s ⊆ closure (Set.Ioi s ∩ {r | TapeRegular t B r}) :=
    fun r hr => isOpen_Ioi.inter_closure ⟨hr, hd r⟩
  have h' : s ∈ closure (Set.Ioi s ∩ {r | TapeRegular t B r}) :=
    closure_minimal h isClosed_closure (by simp [closure_Ioi])
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp h'
  exact ⟨v, tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => (hv n).1⟩,
    fun n => (hv n).1, fun n => (hv n).2⟩

private theorem approx_eventually_close {B : t.Hist} {ι : Type*} {f : ι → t.Cut → t.Cut}
    {l : Filter ι} (hV : t.Valid) (h : TapeApprox t B f l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (∀ w, dist (t.sol (B.instCut (f i)) w) (t.sol B w) < ε) ∧
      (∀ X, |t.deg (B.instCut (f i)) X - t.deg B X| < ε) := by
  obtain ⟨δ, hδ, k⟩ := hV.close_history h.adm hε
  have ev : ∀ᶠ i in l, ∀ m ∈ ({m | m ∈ B} : Set (Move D.K t.Cut)), dist (f i m.X) m.X < δ :=
    (eventually_all_finite B.finite_toSet).mpr fun m hm =>
      (Metric.tendsto_nhds.mp (h.limit m hm)) δ hδ
  exact ev.mono fun i hi => k (f i) fun m hm =>
    ⟨(on_instCut_iff _ _ _).mp (h.adm' i) m hm, hi m hm⟩

private theorem approx_tendsto_sol {B : t.Hist} {ι : Type*} {f : ι → t.Cut → t.Cut}
    {l : Filter ι} (hV : t.Valid) (h : TapeApprox t B f l) (w : ℝ) :
    Tendsto (fun i => t.sol (B.instCut (f i)) w) l (𝓝 (t.sol B w)) :=
  Metric.tendsto_nhds.mpr fun _ hε => (approx_eventually_close t hV h hε).mono fun _ k => k.1 w

private theorem delay_stable (hV : t.Valid) (B : t.Hist) {s : ℝ}
    (hs : TapeRegular t B s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X, t.Small X → len (t.sol B s) - (t.deg B X + s * len X) < δ →
      dist X (t.hn B s) < ε := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨a, ha, ha'⟩ : ∃ a < s, dist (t.hn B a) (t.hn B s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Set.Iio s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  obtain ⟨b, hb, hb'⟩ : ∃ b > s, dist (t.hn B b) (t.hn B s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  refine ⟨min ((s - a) * (ε / 4)) ((b - s) * (ε / 4)),
    lt_min (mul_pos (sub_pos.mpr ha) hε') (mul_pos (sub_pos.mpr hb) hε'), ?_⟩
  intro X hX hdef
  have oa := tape_opt_hn t hV B a
  have ob := tape_opt_hn t hV B b
  have hl := delay_gap_le t hV B oa.1 hX a s
  have hr := delay_gap_le t hV B hX ob.1 s b
  rw [oa.2, sub_self, zero_add] at hl
  rw [ob.2, sub_self, add_zero] at hr
  have hl' := (mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp (hl.trans_lt (lt_min_iff.mp hdef).1)
  have hr' := (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp (hr.trans_lt (lt_min_iff.mp hdef).2)
  rw [dist_comm, dist_eq_d1] at ha'
  rw [dist_eq_d1] at hb'
  rw [dist_eq_d1, d1]
  have ht1 := gap_triangle X (t.hn B b) (t.hn B s)
  have ht2 := gap_triangle (t.hn B s) (t.hn B a) X
  have hg1 : gap (t.hn B b) (t.hn B s) ≤ d1 (t.hn B b) (t.hn B s) :=
    le_add_of_nonneg_right (gap_nonneg _ _)
  have hg2 : gap (t.hn B s) (t.hn B a) ≤ d1 (t.hn B s) (t.hn B a) :=
    le_add_of_nonneg_right (gap_nonneg _ _)
  linarith [ht1, ht2, hl', hr', hg1, hg2, ha', hb']

private theorem approx_tendsto_opt {B : t.Hist} {ι : Type*} {f : ι → t.Cut → t.Cut}
    {l : Filter ι} (hV : t.Valid) (h : TapeApprox t B f l) {s : ℝ} (hr : TapeRegular t B s)
    {F : ι → t.Cut} (hF : ∀ᶠ i in l, t.Opt (B.instCut (f i)) s (F i)) :
    Tendsto F l (𝓝 (t.hn B s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, k⟩ := delay_stable t hV B hr hε
  filter_upwards [approx_eventually_close t hV h (half_pos hδ),
    ((continuous_len.tendsto (t.sol B s)).comp (approx_tendsto_sol t hV h s)).eventually_const_lt
      (show len (t.sol B s) - δ / 2 < len (t.sol B s) by linarith), hF] with i hi hs hFi
  have hFi2 : t.deg (B.instCut (f i)) (F i) + s * len (F i) = len (t.sol (B.instCut (f i)) s) := hFi.2
  have hdeg := (abs_lt.mp (hi.2 (F i))).2
  dsimp only [Function.comp_apply] at hs
  have h1 := k (F i) hFi.1
  have hdef : len (t.sol B s) - (t.deg B (F i) + s * len (F i)) < δ := by
    linarith [hFi2, hdeg, hs]
  exact h1 hdef

private theorem tape_hn_bot (hV : t.Valid) (B : t.Hist) {w : ℝ} (hw : w < 0) :
    t.hn B w = ⊥ := by
  have hop := tape_opt_hn t hV B w
  have hsol : len (t.sol B w) = 0 := sq_zero_len_V hw.le (t.sol B w)
  have hdeg_le : t.deg B (t.hn B w) ≤ 0 := by
    have h1 := tape_deg_append_le t hV (subset_closure hop.1 : t.Adm (t.hn B w)) B []
    rw [List.append_nil] at h1
    have h2 : t.deg [] (t.hn B w) = -t.ht (t.hn B w) := tape_deg_nil t (t.hn B w)
    have h3 : 0 ≤ t.ht (t.hn B w) := tape_ht_nonneg t hV hop.1
    linarith [h1, h2, h3]
  have hlen_nonneg : 0 ≤ len (t.hn B w) := len_nonneg _
  have hlen_le : len (t.hn B w) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : w * len (t.hn B w) < 0 := mul_neg_of_neg_of_pos hw hpos
    linarith [hop.2, hsol, hdeg_le]
  exact len_eq_zero.mp (le_antisymm hlen_le hlen_nonneg)

end Regular

/-! ## 2. Closedness of `Split` and `Cal`, Core Closure (`Core.lean`, `Dense.lean`) -/

section CoreAndDense
variable {D : Script} [TapeTheoryFull] {S : SquareFull D} {Good : S.tape.Cut → Prop}
  {view : ∀ s : S.menu, S.tape.Cut → (S.slot s).obj.Cut}

private theorem isClosed_split (s : S.menu) : IsClosed {X | (S.slot s).Split X} := by
  have eq : {X | (S.slot s).Split X} = ⋂ σ : D.Br, {X | (S.slot s).branch σ X ≤ X} := by
    ext X; simp [BAction.Split]
  rw [eq]
  exact isClosed_iInter fun σ =>
    isClosed_le (Hom.continuous_map ((S.slot s).pr {σ})) continuous_id

private theorem flow_eq_of_act {H : Stage} {M : H.Motion} {T : Tower M}
    {F G : T.Flow} (h : ∀ d, F.act d = G.act d) : F = G := by
  cases F; cases G; congr; exact funext h

private theorem isClosed_cal (s : S.menu) : IsClosed {X | (S.slot s).Cal X} := by
  have eq : {X | (S.slot s).Cal X} =
      (⋂ q : Nat.Primes, ⋂ d : ℝ, {X | ((S.slot s).vert (scriptPow D q d)).map X ≤ X}) ∩
      ⋂ u : FinPlace D.K, {X | (S.slot s).HasFlowRate u X (s.val.rate * len X)} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [eq]
  refine (isClosed_iInter fun q => isClosed_iInter fun d =>
    isClosed_le (Hom.continuous_map ((S.slot s).vert (scriptPow D q d))) continuous_id).inter
    (isClosed_iInter fun u => ?_)
  obtain ⟨F₀, hF₀, _⟩ := (S.slot s).calibrated.eq u
  have heq_u : {X | (S.slot s).HasFlowRate u X (s.val.rate * len X)} =
      {X | F₀.response ((S.slot s).red u X) = s.val.rate * len X} := by
    ext X; constructor
    · rintro ⟨F, hF, hres⟩
      have : F = F₀ := flow_eq_of_act fun d => (hF d).trans (hF₀ d).symm
      exact this ▸ hres
    · intro hres; exact ⟨F₀, hF₀, hres⟩
  rw [heq_u]
  have hcont : Continuous (fun X => F₀.response ((S.slot s).red u X)) :=
    WC.Bundle.continuous_idx_red (A := (S.slot s).can 0) (v := u) 0 (F₀.shift 1 0)
  exact isClosed_eq hcont (continuous_const.mul continuous_len)

private theorem core_len_view (H : SquareFull.CoreFixed S Good view) (s : S.menu)
    {X : S.tape.Cut} (hx : Good X) : len (view s X) = s.val.width * len X := by
  have hrat : ∀ σ : D.Br, scriptBopRat D (scriptProj D {σ}) := fun σ τ => by
    classical
    unfold scriptProj
    by_cases hτ : τ ∈ ({σ} : Set D.Br)
    · rw [ite_eq_left hτ]; exact OpExt.Good.rat OpExt.good_one
    · rw [ite_eq_right hτ]; exact OpExt.rat_zero
  have hsum_rat : ∀ (u : Finset D.Br), scriptBopRat D (∑ σ ∈ u, scriptProj D {σ}) := fun u => by
    classical
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact FSBase.scriptBopRat_zero D
    | @insert a v ha ih =>
      rw [Finset.sum_insert ha]
      intro τ; exact OpExt.Rat.add (hrat a τ) (ih τ)
  have hact0 : (S.slot s).act 0 = 0 := by
    have h0 := (S.slot s).act_add (FSBase.scriptBopRat_zero D) (FSBase.scriptBopRat_zero D)
    rw [add_zero] at h0
    exact add_left_cancel (a := (S.slot s).act 0) (b := (S.slot s).act 0) (c := 0)
      (by rw [add_zero]; exact h0.symm)
  have hsum_pr : ∑ σ : D.Br, (S.slot s).pr {σ} = 1 := by
    have hrec : ∀ (u : Finset D.Br),
        (S.slot s).act (∑ σ ∈ u, scriptProj D {σ}) = ∑ σ ∈ u, (S.slot s).pr {σ} := fun u => by
      classical
      induction u using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, hact0]
      | @insert a v ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (hrat a) (hsum_rat v), ih]
    rw [← hrec Finset.univ, FSBase.sum_scriptProj D, (S.slot s).act_one]; rfl
  have hortho : StageOrtho (fun σ : D.Br => (S.slot s).pr {σ}) :=
    ⟨fun σ => FSBase.BAct.pr_sq (S.slot s).toBAction {σ} (hrat σ),
     fun {σ τ} hne => by
       change ((S.slot s).act (scriptProj D {σ})).comp ((S.slot s).act (scriptProj D {τ})) = 0
       rw [← (S.slot s).act_mul (hrat σ) (hrat τ),
         FSBase.scriptProj_mul_singleton D {σ} τ, ite_eq_right (by simp [hne.symm]), hact0]⟩
  have hlen : len (view s X) = ∑ σ : D.Br, len ((S.slot s).branch σ (view s X)) := by
    have hrec : ∀ (u : Finset D.Br),
        len (⨆ σ ∈ u, ((S.slot s).pr {σ}).map (view s X)) =
          ∑ σ ∈ u, len (((S.slot s).pr {σ}).map (view s X)) := fun u => by
      classical
      induction u using Finset.induction_on with
      | empty => simp [len_bot]
      | @insert a v ha ih =>
        rw [Finset.iSup_insert, Finset.sum_insert ha]
        have hdisj : ((S.slot s).pr {a}).map (view s X) ⊓
            (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (view s X)) = ⊥ := by
          refine le_antisymm ?_ bot_le
          intro x ⟨hxa, hxv⟩
          have ha0 : (S.slot s).pr {a} x = x := by
            obtain ⟨y, _, rfl⟩ := Hom.mem_map.mp hxa
            change ((S.slot s).pr {a} * (S.slot s).pr {a}) y = _
            rw [hortho.sq a]
          have hv0 : (S.slot s).pr {a} x = 0 := by
            have hle : (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (view s X)) ≤ ((S.slot s).pr {a}).ker := by
              refine iSup₂_le fun σ hσ z hz => ?_
              obtain ⟨y, _, rfl⟩ := Hom.mem_map.mp hz
              rw [Hom.mem_ker]
              change ((S.slot s).pr {a} * (S.slot s).pr {σ}) y = 0
              rw [hortho.mul (fun he => ha (by subst he; exact hσ))]; rfl
            exact Hom.mem_ker.mp (hle hxv)
          rw [← ha0, hv0]; exact Cut.zero_mem _
        have hmod := Hom.len_grade (1 : Hom (S.slot s).obj (S.slot s).obj)
          (((S.slot s).pr {a}).map (view s X)) (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (view s X))
        rw [show Hom.comap (1 : Hom (S.slot s).obj (S.slot s).obj) (⨆ σ ∈ v, ((S.slot s).pr {σ}).map (view s X)) =
              ⨆ σ ∈ v, ((S.slot s).pr {σ}).map (view s X) from Cut.ext fun _ => Iff.rfl,
            show Hom.map (1 : Hom (S.slot s).obj (S.slot s).obj) (((S.slot s).pr {a}).map (view s X)) =
              ((S.slot s).pr {a}).map (view s X) from
              Cut.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩,
            hdisj, len_bot] at hmod
        linarith [hmod, ih]
    have hsup_eq : (⨆ σ ∈ (Finset.univ : Finset D.Br), ((S.slot s).pr {σ}).map (view s X)) = view s X :=
      le_antisymm (iSup₂_le fun σ _ => H.split s hx σ)
        (StageOrtho.le_of_map_le hsum_pr fun σ => le_iSup₂_of_le σ (Finset.mem_univ σ) le_rfl)
    have := hrec Finset.univ
    rwa [hsup_eq] at this
  rw [hlen]
  simp only [H.len_branch s _ hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    FSBase.card_br_fixed D]
  have hg : Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D ≠ 0 := (Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed_pos D).ne'
  field_simp [hg]

private theorem core_lipschitzOn (H : SquareFull.CoreFixed S Good view) (s : S.menu) :
    LipschitzOnWith ⟨s.val.width, (mul_pos s.val.t_pos s.val.toBand.ell_pos).le⟩ (view s) {X | Good X} :=
  LipschitzOnWith.of_dist_le_mul fun X hx Y hy => by
    have hcomap1_R : ∀ Z : S.tape.Cut, Hom.comap (1 : Hom S.tape.Reg S.tape.Reg) Z = Z :=
      fun _ => Cut.ext fun _ => Iff.rfl
    have hcomap1_S : ∀ Z : (S.slot s).obj.Cut, Hom.comap (1 : Hom (S.slot s).obj (S.slot s).obj) Z = Z :=
      fun _ => Cut.ext fun _ => Iff.rfl
    have hgap : ∀ A B, Good A → Good B → gap (view s A) (view s B) = s.val.width * gap A B := by
      intro A B hA hB
      have hiA := H.grade hA hB OpExt.good_one
      have hi : view s (A ⊓ B) = view s A ⊓ view s B := by
        have h := (H.show_grade s hA hB OpExt.good_one).1
        have hv1 : (S.slot s).vert 1 = (1 : Hom (S.slot s).obj (S.slot s).obj) := (S.slot s).act_one
        rw [S.tape_valid.act_one, hv1, hcomap1_R, hcomap1_S] at h
        exact h
      have hgAB : Good (A ⊓ B) := by
        have h := hiA.1
        rw [S.tape_valid.act_one, hcomap1_R] at h
        exact h
      rw [gap, gap, ← hi, core_len_view H s hA, core_len_view H s hgAB, mul_sub]
    have hd := by
      calc dist (view s X) (view s Y) = d1 (view s X) (view s Y) := dist_eq_d1 _ _
        _ = gap (view s X) (view s Y) + gap (view s Y) (view s X) := rfl
        _ = s.val.width * gap X Y + s.val.width * gap Y X := by rw [hgap X Y hx hy, hgap Y X hy hx]
        _ = s.val.width * (gap X Y + gap Y X) := by ring
        _ = s.val.width * dist X Y := by rw [dist_eq_d1]; rfl
    exact hd.le

private def widen (H : SquareFull.CoreFixed S Good view) (s : S.menu) (X : S.tape.Cut) :
    (S.slot s).obj.Cut :=
  (Filter.map (view s) (𝓝[{Y | Good Y}] X)).lim

private theorem tendsto_widen (H : SquareFull.CoreFixed S Good view) (s : S.menu)
    {F : ℕ → S.tape.Cut} {X : S.tape.Cut} (h : ∀ i, Good (F i)) (k : Tendsto F atTop (𝓝 X)) :
    Tendsto (fun i => view s (F i)) atTop (𝓝 (widen H s X)) := by
  have hn : Tendsto F atTop (𝓝[{Y | Good Y}] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨k, Eventually.of_forall h⟩
  have hnb : (𝓝[{Y | Good Y}] X).NeBot := hn.neBot
  have hc : Cauchy (Filter.map (view s) (𝓝[{Y | Good Y}] X)) :=
    ((cauchy_nhds (a := X)).mono nhdsWithin_le_nhds).map_of_le
      (core_lipschitzOn H s).uniformContinuousOn (le_principal_iff.mpr self_mem_nhdsWithin)
  exact le_trans (Filter.tendsto_map.comp hn) hc.le_nhds_lim

private theorem dense_fold (H : SquareFull.DenseFixed S Good view) :
    ∃ (Gd : S.tape.Cut → Prop) (vw : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
      (ti : SquareFull.TieFixed S Gd vw),
      ∀ {X}, Good X → (FoldedSqFull.mk S Gd vw ti).Fine X := by
  have hwideCore : SquareFull.CoreFixed S (fun X => X ∈ closure {Y | Good Y}) (widen H.toCoreFixed) :=
    { adm := fun {X} h => closure_minimal (fun _ => H.adm) isClosed_closure h
      bot := subset_closure H.bot
      top := subset_closure H.top
      grade := fun {X Y} hx hy T h => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        obtain ⟨G, hG, kG⟩ := mem_closure_iff_seq_limit.mp hy
        have k := fun i => H.grade (hF i) (hG i) h
        exact ⟨mem_closure_iff_seq_limit.mpr ⟨_, fun i => (k i).1,
            kF.inf_nhds (((Hom.continuous_comap (S.tape.act T)).tendsto _).comp kG)⟩,
          mem_closure_iff_seq_limit.mpr ⟨_, fun i => (k i).2,
            (((Hom.continuous_map (S.tape.act T)).tendsto _).comp kF).sup_nhds kG⟩⟩
      show_grade := fun s {X Y} hx hy T h => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        obtain ⟨G, hG, kG⟩ := mem_closure_iff_seq_limit.mp hy
        have k := fun i => H.grade (hF i) (hG i) h
        have e := fun i => H.show_grade s (hF i) (hG i) h
        have fx := tendsto_widen H.toCoreFixed s hF kF
        have gy := tendsto_widen H.toCoreFixed s hG kG
        exact ⟨tendsto_nhds_unique_of_eventuallyEq
            (tendsto_widen H.toCoreFixed s (fun i => (k i).1)
              (kF.inf_nhds (((Hom.continuous_comap (S.tape.act T)).tendsto _).comp kG)))
            (fx.inf_nhds (((Hom.continuous_comap ((S.slot s).vert T)).tendsto _).comp gy))
            (Eventually.of_forall fun i => (e i).1),
          tendsto_nhds_unique_of_eventuallyEq
            (tendsto_widen H.toCoreFixed s (fun i => (k i).2)
              ((((Hom.continuous_map (S.tape.act T)).tendsto _).comp kF).sup_nhds kG))
            ((((Hom.continuous_map ((S.slot s).vert T)).tendsto _).comp fx).sup_nhds gy)
            (Eventually.of_forall fun i => (e i).2)⟩
      split := fun s {X} hx => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        exact (isClosed_split s).mem_of_tendsto (tendsto_widen H.toCoreFixed s hF kF)
          (Eventually.of_forall fun i => H.split s (hF i))
      len_branch := fun s σ {X} hx => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        exact tendsto_nhds_unique_of_eventuallyEq
          ((continuous_len.tendsto _).comp
            (((Hom.continuous_map ((S.slot s).pr {σ})).tendsto _).comp
              (tendsto_widen H.toCoreFixed s hF kF)))
          (((continuous_len.tendsto _).comp kF).const_mul _)
          (Eventually.of_forall fun i => H.len_branch s σ (hF i))
      cal_branch := fun s σ {X} hx => by
        obtain ⟨F, hF, kF⟩ := mem_closure_iff_seq_limit.mp hx
        exact (isClosed_cal s).mem_of_tendsto
          (((Hom.continuous_map ((S.slot s).pr {σ})).tendsto _).comp
            (tendsto_widen H.toCoreFixed s hF kF))
          (Eventually.of_forall fun i => H.cal_branch s σ (hF i)) }
  have hreg : ∀ {B : S.tape.Hist}, B.Active → B.On (fun X => X ∈ closure {Y | Good Y}) →
      ∀ {w : ℝ}, 0 ≤ w → TapeRegular S.tape B w →
      S.tape.hn B w ∈ closure {Y | Good Y} ∧
        ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ widen H.toCoreFixed s (S.tape.hn B w) := by
    intro B ha hb w hw hr
    obtain ⟨f, hf, kf⟩ := exists_approx S.tape (fun _ => H.adm) hb
    choose F hF kF e using fun i =>
      H.hits ((at_instCut_iff _ _ _).mpr ha) (kf i) w hw
    have k := approx_tendsto_opt S.tape S.tape_valid hf hr (Eventually.of_forall kF)
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨F, hF, k⟩, fun s => ?_⟩
    exact le_of_tendsto_of_tendsto'
      (((Hom.continuous_map (S.ev s w)).tendsto _).comp (approx_tendsto_sol S.tape S.tape_valid hf w))
      (tendsto_widen H.toCoreFixed s hF k) (fun i => e i s)
  have hall : ∀ {B : S.tape.Hist}, B.Active → B.On (fun X => X ∈ closure {Y | Good Y}) →
      ∀ w : ℝ,
      S.tape.hn B w ∈ closure {Y | Good Y} ∧
        ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ widen H.toCoreFixed s (S.tape.hn B w) := by
    intro B ha hb w
    rcases lt_or_ge w 0 with hw | hw
    · rw [tape_hn_bot S.tape S.tape_valid B hw, sq_bot_V hw.le (S.tape.sol B w)]
      refine ⟨subset_closure H.bot, fun s => ?_⟩
      rw [Hom.map_bot]; exact bot_le
    obtain ⟨v, hv, kv, hr⟩ := exists_regular_chain S.tape S.tape_valid B w
    have h := fun i => hreg ha hb (hw.trans (kv i).le) (hr i)
    have k := (tape_hn_right S.tape S.tape_valid B w).comp hv
    have hx := isClosed_closure.mem_of_tendsto k (Eventually.of_forall fun i => (h i).1)
    refine ⟨hx, fun s => ge_of_tendsto (((core_lipschitzOn hwideCore s).continuousOn _ hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨k, Eventually.of_forall fun i => (h i).1⟩)) ?_⟩
    refine Eventually.of_forall fun i => le_trans ?_ ((h i).2 s)
    have hc1 : Op.cost D.n (1 : D.R) = 0 := OpExt.Binary.cost_zero OpExt.binary_one D.n
    have hev := S.ev_send s OpExt.good_one (w := w) (w' := v i)
      (by rw [hc1, add_zero]; exact (kv i).le)
    rw [show (S.slot s).vert 1 = (S.slot s).obj.id from (S.slot s).act_one, Hom.id_comp] at hev
    rw [← hev, Hom.comp_map]
    exact Hom.map_mono _ (S.tape_valid.module_sol B OpExt.good_one
      (show OpScalar (1 : D.R) from ⟨1, (OpExt.scalar_one).symm⟩)
      (by rw [hc1, add_zero]; exact (kv i).le))
  refine ⟨fun X => X ∈ closure {Y | Good Y}, widen H.toCoreFixed,
    { toCoreFixed := hwideCore
      ev_kernel := fun {B} ha hb s w => by
        obtain ⟨f, hf, kf⟩ := exists_approx S.tape (fun _ => H.adm) hb
        exact tendsto_nhds_unique_of_eventuallyEq
          ((continuous_len.tendsto _).comp
            ((approx_tendsto_sol S.tape S.tape_valid hf w).inf_nhds tendsto_const_nhds))
          ((continuous_len.tendsto _).comp
            (approx_tendsto_sol S.tape S.tape_valid hf (w - s.val.width)))
          (Eventually.of_forall fun i =>
            H.ev_kernel ((at_instCut_iff _ _ _).mpr ha) (kf i) s w)
      closed := isClosed_closure
      dense := fun {_} h =>
        closure_mono (t := {Y | Y ∈ closure {Z | Good Z} ∧ S.tape.Small Y})
          (fun _ k => ⟨subset_closure k, H.small k⟩) h
      good_hn := fun ha hb w => (hall ha hb w).1
      ev_le := fun ha hb s w => (hall ha hb w).2 s },
    fun h => ⟨subset_closure h, H.small h⟩⟩

end CoreAndDense

/-! ## 3. Folding a `PackFull.Image` (`Rebuild/Fold.lean`) -/

section Fold
variable {D : Script} [TapeTheoryFull] {P : PackFull D} {S : SquareFull D} (I : Image P S)

private def Domain (Z : S.tape.Cut) : Prop := ∃ X, P.Bounded X ∧ lift I X = Z

open Classical in
private def view (s : S.menu) (Z : S.tape.Cut) : (S.slot s).obj.Cut :=
  if h : Domain I Z then I.slot s h.choose else ⊥

private theorem view_lift (s : S.menu) {X : P.Cuts} (hx : P.Bounded X) :
    view I s (lift I X) = I.slot s X := by
  have d : Domain I (lift I X) := ⟨X, hx, rfl⟩
  rw [view, dite_eq_left d]
  obtain ⟨hy, e⟩ := d.choose_spec
  exact (slot_le I (bounded_good hy) (bounded_good hx) s e.le).antisymm
    (slot_le I (bounded_good hx) (bounded_good hy) s e.ge)

private theorem exists_hist {B : S.tape.Hist} (ha : B.Active) (hb : B.On (Domain I)) :
    ∃ H : P.Hist, P.Valid H ∧ History.instCut (lift I) H = B := by
  induction B with
  | nil => exact ⟨[], pack_valid_nil P, rfl⟩
  | cons m B ih =>
    obtain ⟨X, hx, e⟩ := hb m (List.mem_cons_self ..)
    obtain ⟨H, k, rfl⟩ := ih (fun x h => ha x (List.mem_cons_of_mem m h))
      (fun x h => hb x (List.mem_cons_of_mem m h))
    let m' : Move D.K P.Cuts := { v := m.v, d := m.d, nonneg := m.nonneg, X := X }
    refine ⟨m' :: H,
      ⟨fun x hx' => by
         rcases List.mem_cons.mp hx' with rfl | hmem
         · exact ha m (List.mem_cons_self ..)
         · exact k.active x hmem,
       fun x hx' => by
         rcases List.mem_cons.mp hx' with rfl | hmem
         · exact hx
         · exact k.bounded x hmem⟩, ?_⟩
    change { v := m.v, d := m.d, nonneg := m.nonneg, X := lift I X } :: History.instCut (lift I) H =
      m :: History.instCut (lift I) H
    congr 1
    cases m; simp only at e; subst e; rfl

private theorem dense : SquareFull.DenseFixed S (Domain I) (view I) where
  adm := by rintro _ ⟨X, hx, rfl⟩; exact subset_closure (small I hx)
  bot := ⟨P.lo, bounded_lo P, lift_lo I⟩
  top := ⟨P.hi, bounded_hi P, lift_hi I⟩
  grade := by
    rintro _ _ ⟨X, hx, rfl⟩ ⟨Y, hy, rfl⟩ T ht
    obtain ⟨hk, hi⟩ := bounded_grade hx hy ht
    exact ⟨⟨_, hk, lift_ker I (bounded_good hx) (bounded_good hy) ht⟩,
      ⟨_, hi, lift_img I (bounded_good hx) (bounded_good hy) ht⟩⟩
  show_grade := by
    rintro s _ _ ⟨X, hx, rfl⟩ ⟨Y, hy, rfl⟩ T ht
    obtain ⟨hk, hi⟩ := bounded_grade hx hy ht
    rw [← lift_ker I (bounded_good hx) (bounded_good hy) ht,
      ← lift_img I (bounded_good hx) (bounded_good hy) ht,
      view_lift I s hk, view_lift I s hi, view_lift I s hx, view_lift I s hy]
    exact I.grade s (bounded_good hx) (bounded_good hy) ht
  split := by
    rintro s _ ⟨X, hx, rfl⟩
    rw [view_lift I s hx]
    exact I.split s (bounded_good hx)
  len_branch := by
    rintro s σ _ ⟨X, hx, rfl⟩
    rw [view_lift I s hx, len_lift I (bounded_good hx), I.branch s σ (bounded_good hx)]
  cal_branch := by
    rintro s σ _ ⟨X, hx, rfl⟩
    rw [view_lift I s hx]
    exact I.cal s σ hx
  ev_kernel := fun ha hb s w => by
    obtain ⟨H, k, rfl⟩ := exists_hist I ha hb
    rw [← identify I k]
    exact I.kernel k s w
  small := by rintro _ ⟨X, hx, rfl⟩; exact small I hx
  hits := fun ha hb w hw => by
    obtain ⟨H, k, rfl⟩ := exists_hist I ha hb
    obtain ⟨X, hx, opt, sec⟩ := hit I k hw
    refine ⟨_, ⟨X, hx, rfl⟩, opt, fun s => ?_⟩
    rw [view_lift I s hx, ← sec]
    exact I.ev k hx s w

theorem finish_over (I : Image P S)
    (fee : ∀ {f : Fee D}, f.Valid S.menu → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in PackFull.ultra, P.m * S.fee f ≤ P.credits f n + ε) :
    ∃ F : FoldedSqFull D, F.toSquareFull = S ∧ Nonempty (P.Transfer F) := by
  obtain ⟨Gd, vw, ti, hfine⟩ := dense_fold (dense I)
  refine ⟨⟨S, Gd, vw, ti⟩, rfl, ⟨{
    lift := lift I
    len_lift := fun h => by
      rw [len_lift I h]
      exact (reads_iff P _ _).mp (good_rank h)
    lift_lo := lift_lo I
    lift_hi := lift_hi I
    lift_inf := lift_inf I
    lift_sup := lift_sup I
    lift_gate := lift_gate I
    sp := sp I
    deg := fun h B k =>
      ⟨_, (reads_iff P _ _).mp (bounded_reads h B),
        mul_le_mul_of_nonneg_left (degree_le I k h) P.pos.le⟩
    value := fun k w => by
      rw [value I k w]
      exact (reads_iff P _ _).mp (valid_reads_hi k w)
    fine := fun h => hfine ⟨_, h, rfl⟩
    fee := fun hf ε hε => fee hf ε hε }⟩⟩

end Fold

end Conjectures.Bsd.FsRebuildFixed.PackFold

namespace Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsSweetspotV2.PackFull
open Conjectures.Bsd.ShaOpsSweetspotV2.BinFull (BranchMaps)
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.ShaInitialV2.W7b
open PackGrade PackScale

variable {D : Script} [TapeTheoryFull] {P : PackFull D} {M : Menu}

theorem rebuild_of_racks (R : Racks P) (h : P.Fits M) :
    ∃ F : FoldedSqFull D, F.menu = M ∧ Nonempty (P.Transfer F) := by
  obtain ⟨S, he, ⟨T⟩⟩ := cabinetPortalTheory.create (free P) (Fits.cabinets R h)
  obtain ⟨F, hF, tr⟩ := PackFold.finish_over (Portal.image T) (fun {_} hf => Portal.budget T hf)
  exact ⟨F, (congrArg (fun Z : SquareFull D => Z.menu) hF).trans he, tr⟩

theorem rebuild_branches_of_racks (R : Racks P) (h : P.Fits M)
    (H : ∀ i : P.I, ∀ s : M, BranchMaps ((P.S i.1).slot ⟨s.val, h.sub i.1 s.prop⟩)) :
    ∃ F : FoldedSqFull D, F.menu = M ∧ Nonempty (P.Transfer F) ∧
      ∀ s : F.menu, BranchMaps (F.slot s) := by
  obtain ⟨S, he, ⟨T⟩, hs⟩ := create_with_branches (free P) (Fits.cabinets R h)
    (fun i s => BinFull.Respects.branches _ (resp P i) (R.rack i).toSlotLaws (H i s))
  obtain ⟨F, hF, tr⟩ := PackFold.finish_over (Portal.image T) (fun {_} hf => Portal.budget T hf)
  subst S
  exact ⟨F, he, tr, hs⟩

omit [TapeTheoryFull] in
theorem blockRebuildTheoryFixed_of_racks
    (build : ∀ [TapeTheoryFull] {D : Script} (P : PackFull D) {M : Menu}, P.Fits M → Nonempty (Racks P)) :
    BlockRebuildTheoryFull := by
  intro t
  exact ⟨fun P _ h => rebuild_of_racks (build P h).some h⟩

end Conjectures.Bsd.FsRebuildFixed

end

end FR08fRebuildComplete
