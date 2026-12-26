import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse04

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Coarse arena module 05/06: concatenation of the rebuild chain parts
   FR05dBinPatch, FR02bWcInterval, FR05gRebuildStock, FR07bBinRack. -/

section FR05dBinPatch

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Bin/Patch.lean`).

Totalized interval maps (`Stage.Obj.Hom.patch` and `Tower.Hom.patch`) over
`Conjectures.Bsd.ShaAvImpossibleV1`. Zero `p283`, zero blacklisted imports,
complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.BinPatch

open Classical
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom

section StagePatch

variable {C : Stage} {X Y Z : C.Obj} (D N : X.Cut) (E M : Y.Cut) (K L : Z.Cut)

def homPatch (f : Hom X Y) : Hom (D.interval N) (E.interval M) :=
  if h : f.map D ≤ E ∧ f.map N ≤ M then f.intervalMap D N E M h.1 h.2 else 0

variable {D N E M K L} {f g : Hom X Y}

theorem homPatch_eq (hd : f.map D ≤ E) (hn : f.map N ≤ M) :
    homPatch D N E M f = f.intervalMap D N E M hd hn :=
  dite_eq_left ⟨hd, hn⟩

@[simp] theorem homPatch_id : homPatch D N D N X.id = (D.interval N).id := by
  rw [homPatch_eq (by simp [Hom.id_map]) (by simp [Hom.id_map]), intervalMap_id]

@[simp] theorem homPatch_one : homPatch D N D N (1 : Hom X X) = 1 := homPatch_id

theorem homPatch_add (hd : f.map D ≤ E) (hn : f.map N ≤ M)
    (kd : g.map D ≤ E) (kn : g.map N ≤ M) :
    homPatch D N E M (f + g) = homPatch D N E M f + homPatch D N E M g := by
  rw [homPatch_eq hd hn, homPatch_eq kd kn, ← intervalMap_add, homPatch_eq]

theorem comp_homPatch {t : Hom Y Z} (hd : t.map E ≤ K) (hn : t.map M ≤ L)
    (kd : f.map D ≤ E) (kn : f.map N ≤ M) :
    (homPatch E M K L t).comp (homPatch D N E M f) = homPatch D N K L (t.comp f) := by
  rw [homPatch_eq hd hn, homPatch_eq kd kn, intervalMap_comp, homPatch_eq]

theorem homPatch_mul {f g : Hom X X} (hd : f.Stable D) (hn : f.Stable N)
    (kd : g.Stable D) (kn : g.Stable N) :
    homPatch D N D N (f * g) = homPatch D N D N f * homPatch D N D N g :=
  (comp_homPatch hd hn kd kn).symm

end StagePatch

section TowerPatch

variable {H : Stage} {M : H.Motion} {T S : Tower M}
  (D N : T.Sub) (h : D ≤ N) (E P : S.Sub) (k : E ≤ P)

def towerPatch (f : Tower.Hom T S) : Tower.Hom (D.interval N h) (E.interval P k) :=
  if l : f.Carries D E ∧ f.Carries N P then f.intervalMap D N h E P k l.1 l.2 else 0

variable {D N E P} {f : Tower.Hom T S}

theorem towerPatch_eq (hd : f.Carries D E) (hn : f.Carries N P) :
    towerPatch D N h E P k f = f.intervalMap D N h E P k hd hn :=
  dite_eq_left ⟨hd, hn⟩

theorem towerPatch_sends (hd : f.Carries D E) (hn : f.Carries N P) {L K}
    (hs : f.Sends L K) :
    (towerPatch D N h E P k f).Sends (D.intervalLat N h L) (E.intervalLat P k K) := by
  rw [towerPatch_eq h k hd hn]
  exact Tower.Hom.Sends.intervalMap h k hd hn hs

end TowerPatch

end Conjectures.Bsd.FsRebuildFixed.BinPatch

end

end FR05dBinPatch

section FR02bWcInterval

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Bundle/WC/{Basic, Interval}.lean`).

Clean `WC.Bundle.interval` API under `Conjectures.Bsd.FsRebuildFixed.WcInterval`
(zero namespace collision with `pc2_via_sync`'s `V01aWcCore`/`V01bWcCore`).
Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.WcInterval

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.WC

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem good_quot' (A : W.Bundle) (U : A.obj.Cut) (h : A.Good U) (X : U.quot.Cut) :
    (A.quot U h).Good X ↔ A.Good (U.proj.comap X) := by
  change (A.quot U h).deg X ≠ ⊥ ↔ A.deg (U.proj.comap X) ≠ ⊥
  rw [WC.Bundle.deg_quot']
  simp

theorem deg_subWith' (A : W.Bundle) (U : A.obj.Cut) (R : ∀ v, (A.loc v).Sub)
    (e : ∀ v, R v = A.red v U) (h : A.Good U) (X : U.sub.Cut) :
    (A.subWith U R e h).deg X = A.deg (U.incl.map X) := by
  have he : R = fun v => A.red v U := funext e
  subst he
  exact WC.Bundle.deg_sub' A U h X

theorem span_good (A : W.Bundle) (D N : A.obj.Cut) (le : D ≤ N)
    (hd : A.Good D) (hn : A.Good N) :
    (A.quot D hd).Good (D.proj.map N) := by
  rw [good_quot', Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr le]
  exact hn

def interval (A : W.Bundle) (D N : A.obj.Cut) (le : D ≤ N)
    (hd : A.Good D) (hn : A.Good N) : W.Bundle :=
  (A.quot D hd).subWith _ _ (A.spanSub_eq D N le) (span_good A D N le hd hn)

theorem comap_map_interval {C : Stage} {X : C.Obj} {D N : X.Cut}
    (le : D ≤ N) (U : (D.interval N).Cut) :
    D.proj.comap ((D.proj.map N).incl.map U) = D.pre N U := by
  apply Cut.ext; intro x
  rw [Hom.mem_comap, Hom.mem_map, Cut.mem_pre]
  constructor
  · rintro ⟨y, hy, e⟩
    have hx : x ∈ D.proj.comap (D.proj.map N) :=
      Hom.mem_comap.mpr (e ▸ (D.proj.map N).incl_mem y)
    rw [Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr le] at hx
    refine ⟨hx, ?_⟩
    exact (show y = D.cls N ⟨x, hx⟩ from (D.proj.map N).incl_injective e) ▸ hy
  · exact fun ⟨hx, k⟩ => ⟨_, k, rfl⟩

theorem deg_interval (A : W.Bundle) (D N : A.obj.Cut) (le : D ≤ N)
    (hd : A.Good D) (hn : A.Good N) (X : (D.interval N).Cut) :
    (interval A D N le hd hn).deg X = A.deg (D.pre N X) + ↑(-A.price D) := by
  unfold interval
  have h1 : ((A.quot D hd).subWith _ _ (A.spanSub_eq D N le) (span_good A D N le hd hn)).deg X =
      (A.quot D hd).deg ((D.proj.map N).incl.map X) :=
    deg_subWith' (A.quot D hd) _ _ _ _ X
  have h2 : (A.quot D hd).deg ((D.proj.map N).incl.map X) =
      A.deg (D.proj.comap ((D.proj.map N).incl.map X)) + ↑(-A.price D) :=
    A.deg_quot D hd _
  rw [h1, h2, comap_map_interval le]

theorem good_interval (A : W.Bundle) (D N : A.obj.Cut) (le : D ≤ N)
    (hd : A.Good D) (hn : A.Good N) (X : (D.interval N).Cut) :
    (interval A D N le hd hn).Good X ↔ A.Good (D.pre N X) := by
  change (interval A D N le hd hn).deg X ≠ ⊥ ↔ A.deg (D.pre N X) ≠ ⊥
  rw [deg_interval]
  simp

theorem mass_interval (A : W.Bundle) (D N : A.obj.Cut) (le : D ≤ N)
    (hd : A.Good D) (hn : A.Good N) :
    (interval A D N le hd hn).mass = A.price N - A.price D := by
  apply WC.Bundle.price_eq
  have h := deg_interval A D N le hd hn ⊤
  rw [Cut.pre_top, hn.price] at h
  rw [sub_eq_add_neg, WithBot.coe_add]
  exact h

theorem semistable_interval {A : W.Bundle} (ha : A.Semistable) {D N : A.obj.Cut}
    (le : D ≤ N) (hd : A.Neutral D) (hn : A.Neutral N) :
    (interval A D N le hd.good hn.good).Semistable where
  top := by
    change (interval A D N le hd.good hn.good).deg ⊤ = 0
    have h := deg_interval A D N le hd.good hn.good ⊤
    rw [Cut.pre_top, hn, hd.price, neg_zero, WithBot.coe_zero, add_zero] at h
    exact h
  le U := by
    have h := deg_interval A D N le hd.good hn.good U
    rw [hd.price, neg_zero, WithBot.coe_zero, add_zero] at h
    exact h.trans_le (ha.le (D.pre N U))

end Conjectures.Bsd.FsRebuildFixed.WcInterval

end

end FR02bWcInterval

section FR05gRebuildStock

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Rebuild/Stock.lean`).

Bin section quotient spaces (`denom`, `numer`, `stockObj`, `stock`, `sect`)
and relative section lemmas anchored directly on `ShaOpsSweetspotV2.BinFull`.
Zero `p283`, zero `ShowTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.BinStock

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.BinCounts
open Conjectures.Bsd.FsRebuildFixed.TapeExtra

section Stock

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} (b : BinFull S)

abbrev denom (w : ℝ) := S.tape.sec b.H b.lo (b.a + w)
abbrev numer (w : ℝ) := S.tape.sec b.H b.hi (b.a + w)

theorem denom_le (w : ℝ) : denom b w ≤ numer b w :=
  tape_sec_mono S.tape b.H b.le (b.a + w)

private theorem neutral_sec_aux (B : S.tape.Hist) (X : S.tape.Cut) (w : ℝ) :
    (S.V w).Neutral (S.tape.sec B X w) := by
  have hs := S.neutral w
  have h1 := S.tape_valid.deg_sol B w
  have h2 := S.tape_valid.deg_sat X w
  have hsup := WC.Bundle.supermod' (S.V w) (S.tape.sol B w) (S.tape.sat X w)
  rw [h1, h2, add_zero] at hsup
  have hle_sup := hs.le (S.tape.sol B w ⊔ S.tape.sat X w)
  have hle_inf := hs.le (S.tape.sol B w ⊓ S.tape.sat X w)
  refine le_antisymm hle_inf ?_
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (by
    change (0 : WithBot ℝ) + (0 : WithBot ℝ) ≤ (S.V w).deg (S.tape.sol B w ⊓ S.tape.sat X w) + (0 : WithBot ℝ)
    rw [add_zero]
    exact hsup.trans (add_le_add_right hle_sup _))

theorem neutral_denom (w : ℝ) : (S.V (b.a + w)).Neutral (denom b w) :=
  neutral_sec_aux b.H b.lo (b.a + w)

theorem neutral_numer (w : ℝ) : (S.V (b.a + w)).Neutral (numer b w) :=
  neutral_sec_aux b.H b.hi (b.a + w)

abbrev stockObj (w : ℝ) := (denom b w).interval (numer b w)

abbrev stock (w : ℝ) :=
  WcInterval.interval (S.V (b.a + w)) (denom b w) (numer b w) (denom_le b w)
    (neutral_denom b w).good (neutral_numer b w).good

theorem semistable_stock (w : ℝ) : (stock b w).Semistable :=
  WcInterval.semistable_interval (S.neutral (b.a + w)) (denom_le b w) (neutral_denom b w) (neutral_numer b w)

theorem vol_stock (w : ℝ) : (stockObj b w).vol = b.value [] w := by
  rw [stockObj, Cut.vol_interval, gap, inf_eq_right.mpr (denom_le b w)]
  rfl

/-- Relative sections in the bin. -/
def sect (B : S.tape.Hist) (X : S.tape.Cut) (w : ℝ) : (stockObj b w).Cut :=
  (denom b w).part (numer b w) (S.tape.sec (B ++ b.H) X (b.a + w))

theorem sect_mono (B : S.tape.Hist) {X Y : S.tape.Cut} (h : X ≤ Y) (w : ℝ) :
    sect b B X w ≤ sect b B Y w :=
  Cut.part_mono _ _ (tape_sec_mono S.tape (B ++ b.H) h (b.a + w))

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem sec_le_numer (h : X ≤ b.hi) (B : S.tape.Hist) (w : ℝ) :
    S.tape.sec (B ++ b.H) X (b.a + w) ≤ numer b w := by
  induction B with
  | nil => exact tape_sec_mono S.tape b.H h (b.a + w)
  | cons m B ih =>
    rw [List.cons_append]
    exact le_trans (inf_le_inf (S.tape_valid.sol_anti m _ _) le_rfl) ih

theorem valid_denom_le_sec (k : b.Valid B) (hx : b.lo ≤ X) (w : ℝ) :
    denom b w ≤ S.tape.sec (B ++ b.H) X (b.a + w) := by
  rw [denom, ← binValid_sec_lo k]
  exact tape_sec_mono S.tape (B ++ b.H) hx (b.a + w)

theorem valid_pre_sect (k : b.Valid B) (hx : b.Fine X) (w : ℝ) :
    (denom b w).pre (numer b w) (sect b B X w) = S.tape.sec (B ++ b.H) X (b.a + w) :=
  Cut.pre_part_of_le _ _ (valid_denom_le_sec k hx.lo w) (sec_le_numer hx.hi B w)

theorem valid_len_sect (k : b.Valid B) (hx : b.Fine X) (w : ℝ) :
    len (sect b B X w) = b.count B X w := by
  rw [BinFull.count, binValid_sec_lo k, ← valid_pre_sect k hx, Cut.len_pre,
    inf_eq_right.mpr (denom_le b w), add_sub_cancel_right]

theorem valid_neutral_sect (k : b.Valid B) (hx : b.Fine X) (w : ℝ) :
    (stock b w).Neutral (sect b B X w) := by
  change (stock b w).deg (sect b B X w) = 0
  rw [WcInterval.deg_interval, valid_pre_sect k hx,
    WC.Bundle.Neutral.price (neutral_denom b w), neg_zero, WithBot.coe_zero, add_zero]
  exact neutral_sec_aux (B ++ b.H) X (b.a + w)

theorem valid_sect_le (k : b.Valid B) (hx : b.Fine X) {C : S.tape.Hist}
    (k' : b.Valid C) (hy : b.Fine Y) (w : ℝ) :
    sect b B X w ≤ sect b C Y w ↔
      S.tape.sec (B ++ b.H) X (b.a + w) ≤ S.tape.sec (C ++ b.H) Y (b.a + w) := by
  rw [← Cut.pre_le_pre, valid_pre_sect k hx, valid_pre_sect k' hy]

theorem valid_anchor (k : b.Valid (m :: B)) (w : ℝ) :
    sect b B m.X w ≤ sect b (m :: B) b.hi w := by
  rw [valid_sect_le (binValid_tail k) (binValid_head k) k (fine_high b), List.cons_append]
  exact le_inf (S.tape_valid.sol_cons (binValid_head k).cut.small _ _)
    ((tape_sec_le_sat S.tape _ _ _).trans (tape_sat_mono S.tape (binValid_head k).hi _))

variable (b) in
theorem sect_top (w : ℝ) : sect b [] b.hi w = ⊤ := by
  apply Cut.pre_injective
  rw [Cut.pre_top, valid_pre_sect (valid_nil b) (fine_high b)]
  rfl

end Stock

end Conjectures.Bsd.FsRebuildFixed.BinStock

end

end FR05gRebuildStock

section FR07bBinRack

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
ShaFiniteness/Rebuild/{Dispatch,Display,Rack} and Bin/{Span,View,Fee}.
-/
noncomputable section
namespace Conjectures.Bsd.ShaOpsSweetspotV2.BinFull

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.FsRebuildFixed.BinCore
open Conjectures.Bsd.FsRebuildFixed.BinCounts
open Conjectures.Bsd.FsRebuildFixed.BinPatch
open Conjectures.Bsd.FsRebuildFixed.BinStock
open Conjectures.Bsd.FsRebuildFixed.BinRename
open Conjectures.Bsd.FsRebuildFixed.OpRename
open Conjectures.Bsd.FsRebuildFixed.ChargedSlot

variable {D : Script} [TapeTheoryFull] {S : FoldedSqFull D} (b : BinFull S)
  {f : D.R} {v w : ℝ} {X Y : S.tape.Cut} {B : S.tape.Hist}

def send (f : D.R) (v w : ℝ) : Hom (stockObj b v) (stockObj b w) :=
  homPatch (denom b v) (numer b v) (denom b w) (numer b w) (S.send f (b.a + v) (b.a + w))

theorem shift_cost (h : v + Op.cost D.n f ≤ w) :
    b.a + v + Op.cost D.n f ≤ b.a + w := by rw [add_assoc]; exact add_le_add_right h _

theorem module_sec (B : S.tape.Hist) (X : S.tape.Cut) : S.toSquareFull.Module (S.tape.sec B X) := by
  intro f hf hs v w hw
  exact le_inf ((Hom.map_mono _ inf_le_left).trans (S.tape_valid.module_sol B hf hs hw))
    ((Hom.map_mono _ inf_le_right).trans (S.tape_valid.module_sat X hf hs hw))

theorem send_eq (hf : Op.Good D.n f) (hs : OpScalar f) (hw : v + Op.cost D.n f ≤ w) :
    b.send f v w = (S.send f (b.a+v) (b.a+w)).intervalMap
      (denom b v) (numer b v) (denom b w) (numer b w)
      (module_sec b.H b.lo hf hs (b.shift_cost hw))
      (module_sec b.H b.hi hf hs (b.shift_cost hw)) :=
  homPatch_eq _ _

variable {b}

theorem scalar (k : b.Valid B) (hx : b.Fine X) (hf : Op.Good D.n f)
    (hs : OpScalar f) (hw : v + Op.cost D.n f ≤ w) :
    (b.send f v w).map (sect b B X v) ≤ sect b B X w := by
  rw [b.send_eq hf hs hw, Hom.interval_map_le, valid_pre_sect k hx, valid_pre_sect k hx]
  exact module_sec _ _ hf hs (b.shift_cost hw)

theorem reflect (k : b.Valid B) (hx : b.Fine X) (hf : Op.Good D.n f)
    (hs : OpScalar f) (hne : f ≠ 0) (hw : v + Op.cost D.n f ≤ w) :
    sect b B b.hi v ⊓ (b.send f v w).comap (sect b B X w) = sect b B X v := by
  refine le_antisymm ?_ (le_inf (sect_mono b B hx.hi v) ((Hom.gc ..).mp (scalar k hx hf hs hw)))
  rw [← Cut.pre_le_pre, Cut.pre_inf, valid_pre_sect k (fine_high b), valid_pre_sect k hx,
    b.send_eq hf hs hw, Hom.pre_comap, valid_pre_sect k hx]
  refine le_inf (inf_le_left.trans (tape_sec_le_sol ..)) (inf_le_right.trans
    (inf_le_right.trans ?_))
  rw [TapeFull.sec, Hom.comap_inf, S.tape_valid.comap_sat_scalar hf hs hne (b.shift_cost hw)]
  exact inf_le_right

theorem one_ne (D : Script) : (1 : D.R) ≠ 0 := by
  intro he
  exact OpExt.scalar_ne_zero (S := D.S) (G := Gate) (one_ne_zero (α := NSA.Hy D.K))
    (by rw [OpExt.scalar_one, he])

theorem closed (k : b.Valid B) (hx : b.Fine X) (hw : v ≤ w) :
    (b.send 1 v w).comap (sect b B X w) = sect b B X v := by
  apply Cut.pre_injective
  rw [b.send_eq OpExt.good_one (script_scalar_one D) (script_wc_one hw), Hom.pre_comap,
    valid_pre_sect k hx, valid_pre_sect k hx]
  have h : (S.send 1 (b.a + v) (b.a + w)).comap (S.tape.sec (B ++ b.H) X (b.a + w)) =
      S.tape.sec (B ++ b.H) X (b.a + v) := by
    have hl := add_le_add_right hw b.a
    simp only [TapeFull.sec, Hom.comap_inf, S.tape_valid.prefixClosed_sol _ hl,
      S.tape_valid.comap_sat_scalar OpExt.good_one (script_scalar_one D) (one_ne D) (script_wc_one hl)]
  rw [h, inf_eq_right.mpr (sec_le_numer hx.hi ..)]

theorem clear {m : Move D.K S.tape.Cut} (k : b.Valid (m :: B))
    (hf : Op.Good D.n f) (hs : OpScalar f) (hd : Op.DivAt D.n (VPlaceRep m.v.2) m.d f)
    (hw : v + Op.cost D.n f ≤ w) :
    (b.send f v w).map (sect b B b.hi v) ≤ sect b (m :: B) b.hi w := by
  rw [b.send_eq hf hs hw, Hom.interval_map_le, valid_pre_sect (binValid_tail k) (fine_high b),
    valid_pre_sect k (fine_high b), List.cons_append]
  exact le_inf ((Hom.map_mono _ (tape_sec_le_sol ..)).trans
    (S.tape_valid.sol_shift m _ hf hs hd (b.shift_cost hw)))
    ((Hom.map_mono _ (tape_sec_le_sat ..)).trans
      (S.tape_valid.module_sat _ hf hs (b.shift_cost hw)))

theorem sect_bot (k : b.Valid B) (w : ℝ) : sect b B b.lo w = ⊥ := by
  rw [← len_eq_zero, valid_len_sect k (fine_low b), count, sub_self]

theorem inj_scalar (b : BinFull S) (hf : Op.Good D.n f) (hs : OpScalar f)
    (hne : f ≠ 0) (hw : v + Op.cost D.n f ≤ w) : Function.Injective (b.send f v w) := by
  rw [← Hom.ker_eq_bot]
  have h := reflect (valid_nil b) (fine_low b) hf hs hne hw
  rw [sect_top, top_inf_eq, sect_bot (valid_nil b), sect_bot (valid_nil b)] at h
  exact h

variable (b) (s : S.menu)
abbrev vLo := S.view s b.lo
abbrev vHi := S.view s b.hi
abbrev spanObj := (b.vLo s).interval (b.vHi s)
def view (X : S.tape.Cut) := (b.vLo s).part (b.vHi s) (S.view s X)
def ev (w : ℝ) : Hom (stockObj b w) (b.spanObj s) :=
  homPatch (denom b w) (numer b w) (b.vLo s) (b.vHi s) (S.ev s (b.a + w))

theorem vLe : b.vLo s ≤ b.vHi s :=
  (core_view_le_view S s b.fine_lo.good b.fine_hi.good).mpr b.le

theorem pre_view (hx : b.Good X) : (b.vLo s).pre (b.vHi s) (b.view s X) = S.view s X :=
  Cut.pre_part_of_le _ _ ((core_view_le_view S s b.fine_lo.good hx.cut).mpr hx.lo)
    ((core_view_le_view S s hx.cut b.fine_hi.good).mpr hx.hi)

theorem view_lo : b.view s b.lo = ⊥ := by
  apply Cut.pre_injective
  rw [b.pre_view s (good_lo b), Cut.pre_bot, inf_eq_right.mpr (b.vLe s)]

theorem view_hi : b.view s b.hi = ⊤ := by
  apply Cut.pre_injective
  rw [b.pre_view s (good_hi b), Cut.pre_top]

theorem span_vol : (b.spanObj s).vol = s.val.width * b.mass := by
  rw [spanObj, Cut.vol_interval, gap, inf_eq_right.mpr (b.vLe s), vLo, vHi,
    core_len_view S s b.fine_hi.good, core_len_view S s b.fine_lo.good, mass, wt, mul_sub]


theorem ev_denom (w : ℝ) : (S.ev s (b.a+w)).map (denom b w) ≤ b.vLo s :=
  fine_ev_sec b.fine_lo _ _ _

theorem ev_numer (w : ℝ) : (S.ev s (b.a+w)).map (numer b w) ≤ b.vHi s :=
  fine_ev_sec b.fine_hi _ _ _

theorem ev_eq (w : ℝ) : b.ev s w = (S.ev s (b.a+w)).intervalMap
    (denom b w) (numer b w) (b.vLo s) (b.vHi s) (b.ev_denom s w) (b.ev_numer s w) :=
  homPatch_eq _ _

theorem surj (hw : s.val.width + b.δ ≤ w) : Function.Surjective (b.ev s w) := by
  rw [← Hom.range_eq_top]
  apply Cut.pre_injective
  have e : (S.ev s (b.a+w)).map (numer b w) = b.vHi s :=
    optimizer_surj b.valid b.fine_hi b.opt_hi s (by linarith)
  rw [Cut.pre_top, b.ev_eq s w, Hom.pre_range, e, sup_eq_right.mpr inf_le_left]

theorem ev_send_one (hw : v ≤ w) : (b.ev s w).comp (b.send 1 v w) = b.ev s v := by
  have c := script_wc_one (D := D) hw
  rw [ev, send, comp_homPatch (b.ev_denom s w) (b.ev_numer s w)
    (module_sec b.H b.lo OpExt.good_one (script_scalar_one D) (b.shift_cost c))
    (module_sec b.H b.hi OpExt.good_one (script_scalar_one D) (b.shift_cost c)),
    ShaOpsAccessProof.cabinet_ev_send_one S.toCabinetFull s (add_le_add_right hw b.a)]
  rfl

variable {b}
theorem ev_sect (k : b.Valid B) (hx : b.Fine X) (w : ℝ) :
    (b.ev s w).map (sect b B X w) ≤ b.view s X := by
  rw [b.ev_eq s w, Hom.interval_map_le, valid_pre_sect k hx, b.pre_view s (binFine_good hx)]
  exact fine_ev_sec hx.cut _ _ _

private theorem len_ev_sec (H : FoldedValidFull S B) (hx : S.Fine X) (ho : S.tape.Opt B v X)
    (w : ℝ) : len ((S.ev s w).map (S.tape.sec B X w)) =
      len (S.tape.sec B X w) - len (S.tape.sec B X (w - s.val.width)) := by
  rw [← (optimizer_cover H hx ho s w).2, eq_sub_iff_add_eq]
  exact (S.ev s w).rank _

theorem kernel_wide (k : b.Valid B) (hw : s.val.width ≤ w) :
    len (sect b B b.hi w ⊓ (b.ev s w).ker) = len (sect b B b.hi (w - s.val.width)) := by
  have e : (S.ev s (b.a+w)).map (S.tape.sec (B ++ b.H) b.lo (b.a+w)) = b.vLo s :=
    optimizer_surj (binValid_append k) b.fine_lo (binValid_opt_lo k) s (by linarith)
  apply add_left_cancel (a := len ((b.ev s w).map (sect b B b.hi w)))
  rw [Hom.rank, valid_len_sect k (fine_high b), valid_len_sect k (fine_high b),
    b.ev_eq, Hom.len_interval_map, valid_pre_sect k (fine_high b), gap,
    inf_eq_right.mpr (e.ge.trans (Hom.map_mono _ (tape_sec_mono S.tape (B ++ b.H) b.le _))),
    len_ev_sec s (binValid_append k) b.fine_hi (binValid_opt_hi k)]
  have dd := len_ev_sec s (binValid_append k) b.fine_lo (binValid_opt_lo k) (b.a+w)
  rw [e] at dd
  rw [dd, count, count, add_sub_assoc]
  ring

theorem inj (b : BinFull S) (hw : w ≤ s.val.width) : Function.Injective (b.ev s w) := by
  have h := kernel_wide s (valid_nil b) (w := s.val.width) le_rfl
  rw [sect_top, top_inf_eq, sub_self, valid_len_sect (valid_nil b) (fine_high b),
    binValid_count_zero (valid_nil b) b.le le_rfl, len_eq_zero, Hom.ker_eq_bot] at h
  rw [← b.ev_send_one s hw]
  exact h.comp (b.inj_scalar OpExt.good_one (script_scalar_one D) (one_ne D) (script_wc_one hw))

theorem kernel (k : b.Valid B) (w : ℝ) :
    len (sect b B b.hi w ⊓ (b.ev s w).ker) = len (sect b B b.hi (w - s.val.width)) := by
  rcases le_total s.val.width w with hw | hw
  · exact kernel_wide s k hw
  · rw [Hom.ker_eq_bot.mpr (inj s b hw), inf_bot_eq, len_bot, valid_len_sect k (fine_high b),
      binValid_count_zero k b.le (sub_nonpos.mpr hw)]


open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.ChargeCore
open Conjectures.Bsd.ShaOpsAccessProof (plate_good_can)

variable (b)

theorem good_vLo : ((S.slot s).can 0).Good (b.vLo s) := by
  apply (plate_good_can (S.slot s) (b.a + s.val.width)).mp
  have e := optimizer_surj b.valid b.fine_lo b.opt_lo s le_rfl
  unfold vLo
  erw [← e]
  exact (S.ev_integral s _).rational.map (neutral_denom b s.val.width).good

theorem good_vHi : ((S.slot s).can 0).Good (b.vHi s) := by
  apply (plate_good_can (S.slot s) (b.a + (b.δ + s.val.width))).mp
  have e := optimizer_surj b.valid b.fine_hi b.opt_hi s (add_assoc b.a b.δ s.val.width).le
  unfold vHi
  erw [← e]
  exact (S.ev_integral s _).rational.map (neutral_numer b (b.δ + s.val.width)).good

abbrev span (w : ℝ) :=
  WcInterval.interval (chargedWithFull S b.H s (b.a+w)) (b.vLo s) (b.vHi s)
    (b.vLe s) ((good_chargedFixed S b.H s _).mpr (b.good_vLo s))
      ((good_chargedFixed S b.H s _).mpr (b.good_vHi s))


section Descend
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A C : W.Bundle}
open WcInterval

private theorem cls_integral (L N : A.obj.Cut) (le : L ≤ N) (hl : A.Good L) (hn : A.Good N) :
    (A.sub N hn).Integral (interval A L N le hl hn) (L.cls N) :=
  WC.Bundle.Fee.subMapWith N _ hn (span_good A L N le hl hn) (A.integral_proj L hl) le_rfl

private theorem descend_ev (L N : A.obj.Cut) (le : L ≤ N) (hl : A.Good L) (hn : A.Good N)
    (E M : C.obj.Cut) (em : E ≤ M) (he : C.Good E) (hm : C.Good M)
    {g : Stage.Obj.Hom A.obj C.obj} (ld : g.map L ≤ E) (ln : g.map N ≤ M)
    (h : (A.sub N hn).Integral C (g.comp N.incl)) :
    (interval A L N le hl hn).Integral (interval C E M em he hm)
      (g.intervalMap L N E M ld ln) := by
  refine WC.Bundle.fee_of_pre_epi (cls_integral L N le hl hn) (L.cls_surjective N) ?_ ?_
  · have e : N.incl.map (L.cls N).ker = L := by
      change L.pre N ⊥ = L
      rw [Cut.pre_bot, inf_eq_right.mpr le]
    erw [WC.Bundle.deg_sub', e, WC.Bundle.deg_top, WC.Bundle.deg_top, mass_interval,
      WC.Bundle.mass_sub, hl.price, ← WithBot.coe_add, add_sub_cancel]
  · have comm : (g.intervalMap L N E M ld ln).comp (L.cls N) =
        (E.cls M).comp (g.subMap N M ln) :=
      Stage.Obj.Hom.ext fun x => g.intervalMap_cls L N E M ld ln x
    erw [comm]
    have z : (A.sub N hn).Integral (C.sub M hm) (g.subMap N M ln) :=
      (WC.Bundle.fee_incl_iff hm).mpr h
    exact (cls_integral E M em he hm).comp z

end Descend

theorem integral_ev (w : ℝ) (hp : Ready.PassEv S b.H s (b.a+w)) :
    (stock b w).Integral (b.span s w) (b.ev s w) := by
  rw [b.ev_eq]
  exact descend_ev _ _ _ _ _ _ _ _ _ _ (b.ev_denom s w) (b.ev_numer s w)
    (Ready.integral_sec_of_pass (X := b.hi) hp (neutral_numer b w).good)

abbrev rLo (u : ShaAvImpossibleV1.FinPlace D.K) := (S.slot s).red u (b.vLo s)
abbrev rHi (u : ShaAvImpossibleV1.FinPlace D.K) := (S.slot s).red u (b.vHi s)
theorem rLe (u) : b.rLo s u ≤ b.rHi s u := (S.slot s).red_mono u (b.vLe s)

def res (t : S.menu) := homPatch (b.vLo s) (b.vHi s) (b.vLo t) (b.vHi t) (S.res s t)
def rhot (t : S.menu) (u) := towerPatch _ _ (b.rLe s u) _ _ (b.rLe t u) (S.rhot s t u)

theorem res_ev {s t : S.menu} (h : t.val.Thin s.val) (w : ℝ) :
    (b.res s t).comp (b.ev s w) = b.ev t w := by
  have lo : (S.res s t).map (b.vLo s) ≤ b.vLo t := (fine_res b.fine_lo h).le
  have hi : (S.res s t).map (b.vHi s) ≤ b.vHi t := (fine_res b.fine_hi h).le
  rw [res, ev, comp_homPatch lo hi (b.ev_denom s w) (b.ev_numer s w), S.res_ev h]
  rfl

variable {b} {e : Gate →* Gate}
namespace Respects
variable (h : b.Respects e) {T : D.Bop}

private theorem stable_rename (hx : S.Good X) (k : scriptBopRat D T)
    (hs : ∀ σ, S.tape.Stable (opRename e (T σ)) X) (he : Function.Injective e) :
    ((S.slot s).act (scriptRename D e T)).Stable (S.view s X) := by
  classical
  intro y hy
  have hy' := DFunLike.congr_fun (slot_projectors_sum S s) y
  rw [Hom.one_apply, Hom.sum_apply] at hy'
  rw [← hy']
  suffices ∀ a : Finset D.Br, (∑ i ∈ a, ((S.slot s).pr {i}) y) ∈ S.view s X from
    this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Cut.zero_mem _
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    refine Cut.add_mem _ ?_ ih
    have z := BAct.branch_act (S.slot s).toBAction i (scriptBopRat_proj' _)
      (scriptBopRat_rename k he) (fun _ => Rat.opRename e he (k i)) (S.view s X)
    have mem : ((S.slot s).pr {i}) y ∈ (S.slot s).branch i
        (((S.slot s).act (scriptRename D e T)).map (S.view s X)) := ⟨y,hy,rfl⟩
    rw [z] at mem
    exact (core_stable_view_iff S s hx (Rat.opRename e he (k i))).mpr (hs i)
      (Hom.map_mono _ (S.tie.split s hx i) mem)

theorem stable_vLo (k : scriptBopRat D T) (h : b.Respects e) :
    ((S.slot s).act (scriptRename D e T)).Stable (b.vLo s) :=
  stable_rename s b.fine_lo.good k (fun i => resp_stable_rename_lo h (k i)) h.inj

theorem stable_vHi (k : scriptBopRat D T) (h : b.Respects e) :
    ((S.slot s).act (scriptRename D e T)).Stable (b.vHi s) :=
  stable_rename s b.fine_hi.good k (fun i => resp_stable_rename_hi h (k i)) h.inj

def action (h : b.Respects e) (s : S.menu) : BAction D (b.spanObj s) where
  act T := homPatch _ _ _ _ ((S.slot s).act (scriptRename D e T))
  act_one := by rw [map_one, (S.slot s).act_one, homPatch_id]
  act_add k l := by
    rw [map_add, (S.slot s).act_add (scriptBopRat_rename k h.inj) (scriptBopRat_rename l h.inj)]
    exact homPatch_add (stable_vLo s k h) (stable_vHi s k h) (stable_vLo s l h) (stable_vHi s l h)
  act_mul k l := by
    rw [map_mul, (S.slot s).act_mul (scriptBopRat_rename k h.inj) (scriptBopRat_rename l h.inj)]
    exact homPatch_mul (stable_vLo s k h) (stable_vHi s k h) (stable_vLo s l h) (stable_vHi s l h)

theorem view_grade (hx : b.Good X) (hy : b.Good Y) (k : Op.Rat D.n f) :
    b.view s (X ⊓ (S.tape.act (opRename e f)).comap Y) =
      b.view s X ⊓ ((h.action s).vert f).comap (b.view s Y) ∧
    b.view s ((S.tape.act (opRename e f)).map X ⊔ Y) =
      ((h.action s).vert f).map (b.view s X) ⊔ b.view s Y := by
  have r := Rat.opRename e h.inj k
  have l : ((S.slot s).vert (opRename e f)).Stable (b.vLo s) :=
    (core_stable_view_iff S s b.fine_lo.good r).mpr (resp_stable_rename_lo h k)
  have u : ((S.slot s).vert (opRename e f)).Stable (b.vHi s) :=
    (core_stable_view_iff S s b.fine_hi.good r).mpr (resp_stable_rename_hi h k)
  have g := Hom.pre_grade _ _ _ _ _ l u (b.view s X) (b.view s Y)
  dsimp only at g
  rw [b.pre_view s hx, b.pre_view s hy] at g
  have ev : (h.action s).vert f = ((S.slot s).vert (opRename e f)).intervalMap _ _ _ _ l u :=
    homPatch_eq l u
  rw [ev]
  constructor
  · rw [view, core_view_inf S s hx.cut (core_comap_good S hy.cut r),
      core_view_comap S s hy.cut r, ← g.1]
    exact Cut.part_pre ..
  · rw [view, core_view_sup S s (core_map_good S hx.cut r) hy.cut,
      core_view_map S s hx.cut r, ← g.2]
    exact Cut.part_pre ..

theorem pr_interval (σ : D.Br) : (h.action s).pr {σ} =
    ((S.slot s).pr {σ}).intervalMap (b.vLo s) (b.vHi s) (b.vLo s) (b.vHi s)
      (S.tie.split s b.fine_lo.good σ) (S.tie.split s b.fine_hi.good σ) := by
  change homPatch _ _ _ _ ((S.slot s).act (scriptRename D e (scriptProj D {σ}))) = _
  rw [scriptRename_proj]
  exact homPatch_eq _ _

theorem split_view (hx : b.Good X) : (h.action s).Split (b.view s X) := by
  intro σ
  rw [BAction.branch, pr_interval]
  erw [Hom.interval_map_le, b.pre_view s hx]
  exact S.tie.split s hx.cut σ

theorem len_branch (σ : D.Br) (hx : b.Good X) :
    len ((h.action s).branch σ (b.view s X)) = s.val.width / Conjectures.Bsd.ShaInitialV2.Fixed.scriptGFixed D * b.wt X := by
  rw [BAction.branch, pr_interval]
  erw [Hom.len_interval_map, b.pre_view s hx]
  have e : (S.slot s).branch σ (S.view s X) ⊓ b.vLo s = (S.slot s).branch σ (b.vLo s) := by
    apply le_antisymm
    · intro y hy
      have hf := Hom.projector_apply (BAct.pr_sq (S.slot s).toBAction {σ} (scriptBopRat_proj' _))
        (Hom.map_le_range _ _ hy.1)
      exact ⟨y, hy.2, hf⟩
    · exact le_inf (Hom.map_mono _ ((core_view_le_view S s b.fine_lo.good hx.cut).mpr hx.lo))
        (S.tie.split s b.fine_lo.good σ)
  change gap ((S.slot s).branch σ (S.view s X)) (b.vLo s) = _
  rw [gap, e, vLo, S.tie.len_branch s σ hx.cut, S.tie.len_branch s σ b.fine_lo.good, wt, mul_sub]

theorem res_act {s t : S.menu} (k : t.val.Thin s.val) (hr : scriptBopRat D T) :
    (b.res s t).comp ((h.action s).act T) = ((h.action t).act T).comp (b.res s t) := by
  have lo : (S.res s t).map (b.vLo s) ≤ b.vLo t := (fine_res b.fine_lo k).le
  have hi : (S.res s t).map (b.vHi s) ≤ b.vHi t := (fine_res b.fine_hi k).le
  simp only [action, res]
  rw [comp_homPatch lo hi (stable_vLo s hr h) (stable_vHi s hr h),
    comp_homPatch (stable_vLo t hr h) (stable_vHi t hr h) lo hi,
    S.res_act k (scriptBopRat_rename hr h.inj)]

end Respects


open Tower
private theorem subPart_down {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) (t : ℝ) :
    (ShaOpsSweetspotV2.subPart U L K).down t = ShaOpsSweetspotV2.subPart U (L.down t) (K.down t) :=
  Tower.Lat.ext fun x => by
    obtain ⟨y, rfl⟩ := (T.roll t).surjective x
    rw [Lat.roll_mem_down]
    constructor
    · intro hy
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hy
      rw [map_add]
      exact AddSubgroup.mem_sup.mpr
        ⟨T.roll t a, ⟨Lat.roll_mem_down.mpr ha.1, U.rolls t ha.2⟩,
         T.roll t b, Lat.roll_mem_down.mpr hb, rfl⟩
    · intro hy
      obtain ⟨a, ha, b, hb, heq⟩ := AddSubgroup.mem_sup.mp hy
      obtain ⟨a', rfl⟩ := (T.roll t).surjective a
      obtain ⟨b', rfl⟩ := (T.roll t).surjective b
      have hsum : a' + b' = y := (T.roll t).injective (by rwa [map_add])
      rw [← hsum]
      exact AddSubgroup.mem_sup.mpr
        ⟨a', ⟨Lat.roll_mem_down.mp ha.1, by
            have hroll := U.rolls (-t) ha.2
            have heq : T.roll (-t) (T.roll t a') = a' := by
              rw [T.roll_roll, add_neg_cancel, T.roll_zero]
            exact heq ▸ hroll⟩,
         b', Lat.roll_mem_down.mp hb, rfl⟩


variable (b)
theorem adjust_down (u) (L : ((S.slot s).loc u).Lat) (d : ℝ) (B : S.tape.Hist) :
    adjustFull S B s u (L.down d) = (adjustFull S B s u L).down d := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [adjustFull_cons, adjustFull_cons, ih]
    split
    · rw [boardShift_down, subPart_down]
    · rfl

abbrev ind (u) := (b.rLo s u).intervalLat _ (b.rLe s u)
abbrev patchHot (t : S.menu) (u) := towerPatch _ _ (b.rLe s u) _ _ (b.rLe t u)

theorem sync_patch (t : S.menu) (w w' : ℝ) (u)
    {f : Stage.Obj.Hom (S.slot s).obj (S.slot t).obj}
    {g : Tower.Hom ((S.slot s).loc u) ((S.slot t).loc u)}
    (hd : f.map (b.vLo s) ≤ b.vLo t) (hn : f.map (b.vHi s) ≤ b.vHi t)
    (h : (chargedWithFull S b.H s (b.a+w)).Sync (chargedWithFull S b.H t (b.a+w')) f u g) :
    (b.span s w).Sync (b.span t w')
      (homPatch (b.vLo s) (b.vHi s) (b.vLo t) (b.vHi t) f) u (b.patchHot s t u g) := by
  have gd : g.Carries (b.rLo s u) (b.rLo t u) := h.carries hd
  have gn : g.Carries (b.rHi s u) (b.rHi t u) := h.carries hn
  erw [homPatch_eq hd hn, patchHot, towerPatch_eq _ _ gd gn]
  unfold Stage.Obj.Hom.intervalMap Tower.Hom.intervalMap span WcInterval.interval
  exact (h.quotMap _ _ _ _ hd).subMapWith _ _ _ _ _ _

theorem sends_power (u) (q) (d) {L K : ((S.slot s).loc u).Lat}
    (h : ((S.slot s).hot u (scriptLift D (scriptPow D q d))).Sends L K) :
    ((S.slot s).hot u (scriptLift D (scriptPow D q d))).Sends
      (adjustFull S b.H s u L) (adjustFull S b.H s u K) :=
  (valid_current b.valid).hot_adjust s (ShaOpsAccessProof.script_bop_rat_pow D q d)
    (fun m hm _ _ => S.tape_valid.stable_scalar (script_rat_pow D q d) (script_scalar_pow D q d)
      (S.tie.adm (b.valid.fine m hm).good)) h

variable {b}

namespace Respects
variable (h : b.Respects e)
include h
theorem sends_patch {T : D.Bop} (k : scriptBopRat D T) (u) {L K : ((S.slot s).loc u).Lat}
    (hs : ((S.slot s).hot u (scriptRename D e T)).Sends L K) :
    (b.patchHot s s u ((S.slot s).hot u (scriptRename D e T))).Sends (b.ind s u L) (b.ind s u K) :=
  towerPatch_sends _ _ (((S.slot s).sync (scriptBopRat_rename k h.inj) 0 0 u).carries
    (stable_vLo s k h)) (((S.slot s).sync (scriptBopRat_rename k h.inj) 0 0 u).carries
    (stable_vHi s k h)) hs

omit h
abbrev board (h : b.Respects e) (s : S.menu) : Board D S.W s.val where
  toFace := (b.span s 0).face
  coat w := (b.span s w).coat
  toBAction := h.action s
  enf u := b.ind s u (enfs S b.H s u)
  enf_fin := by
    filter_upwards [enfs_fin S b.H s, (S.slot s).enf_fin, basesWithFull_fin S b.H s] with u he hf hg
    exact congrArg (b.ind s u) (he.trans (hf.trans hg.symm))
  hot u T := b.patchHot s s u ((S.slot s).hot u (scriptRename D e T))
  sync k w w' u := b.sync_patch s s w w' u (stable_vLo s k h) (stable_vHi s k h)
    ((S.slot s).sync (scriptBopRat_rename k h.inj) (b.a+w) (b.a+w') u)
  pow_pos u d hd := by
    apply h.sends_patch s (ShaOpsAccessProof.script_bop_rat_pow D u.1 d) u
    rw [scriptRename_pow]
    exact b.sends_power s u u.1 d ((S.slot s).pow_pos u hd)
  pow_lo u d := by
    change Tower.Hom.Sends _ (b.ind s u (basesWithFull S b.H s u))
      ((b.ind s u (basesWithFull S b.H s u)).down _)
    rw [ind, ← Tower.Sub.intervalLat_down]
    apply h.sends_patch s (ShaOpsAccessProof.script_bop_rat_pow D u.1 d) u
    rw [scriptRename_pow, basesWithFull, ← adjust_down]
    exact b.sends_power s u u.1 d ((S.slot s).pow_lo u d)

include h
theorem integral_vert (k : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (b.span s v).Integral (b.span s w) ((h.board s).vert f) := by
  have hr := OpExt.Good.rat k
  have cost : b.a+v + Op.cost D.n (opRename e f) ≤ b.a+w := by
    rw [cost_opRename e h.inj]; exact b.shift_cost hw
  have H := (valid_current b.valid).integral_vert s (Good.opRename e h.inj k)
    (resp_stable_rename h hr) cost
  have lo := stable_vLo s (T := scriptLift D f) (fun _ => hr) h
  have hi := stable_vHi s (T := scriptLift D f) (fun _ => hr) h
  change (b.span s v).Fee (b.span s w) (homPatch (b.vLo s) (b.vHi s) (b.vLo s) (b.vHi s)
    ((S.slot s).act (scriptRename D e (scriptLift D f)))) 0
  erw [homPatch_eq lo hi]
  unfold Stage.Obj.Hom.intervalMap span WcInterval.interval
  exact (WC.Bundle.Fee.quotMap _ _ _ _ H lo).subMapWith _ _ _ _ _

end Respects


/-- Both local lattice laws evaluated at the branch embedding.
The other three plate laws already follow from the cabinet field. -/
structure BranchMaps {W : WC (scriptWt D)} [W.Sound] {t : Stamp} (Q : Plate D W t) : Prop where
  enf_maps {T : D.Bop} : scriptBopRat D T → ∀ u : ShaAvImpossibleV1.FinPlace D.K,
    (∀ br, Op.IntegralAt (D.emb (VPlaceRep u.2) br) (T br)) →
    (Q.hot u T).Sends (Q.enf u) (Q.enf u)
  base_maps {T : D.Bop} : scriptBopRat D T → ∀ u : ShaAvImpossibleV1.FinPlace D.K,
    (∀ br, Op.IntegralAt (D.emb (VPlaceRep u.2) br) (T br)) →
    Script.Bop.BlockConst T (VPlaceRep u.2) → (Q.hot u T).Sends (Q.base u) (Q.base u)


namespace Respects
variable (h : b.Respects e)
theorem honors_rename {T : D.Bop} (k : scriptBopRat D T) (u) (h : b.Respects e) :
    Honors S b.H u (scriptRename D e T) :=
  fun m hm σ _ => resp_stable_rename h (k σ) m hm

theorem sends_rename {T : D.Bop} (k : scriptBopRat D T) (u)
    {L : ((S.slot s).loc u).Lat}
    (h : b.Respects e)
    (hs : ((S.slot s).hot u (scriptRename D e T)).Sends L L) :
    ((h.board s).hot u T).Sends (b.ind s u (adjustFull S b.H s u L))
      (b.ind s u (adjustFull S b.H s u L)) :=
  h.sends_patch s k u ((valid_current b.valid).hot_adjust s (scriptBopRat_rename k h.inj)
    (honors_rename k u h) hs)

theorem integral_pr (σ : D.Br) (w : ℝ) :
    ((h.board s).sep w).Integral ((h.board s).sep w) ((h.board s).pr {σ}) := by
  have H := (valid_current b.valid).integral_pr s σ (b.a+w)
  have lo : ((S.slot s).pr {σ}).Stable (b.vLo s) := S.tie.split s b.fine_lo.good σ
  have hi : ((S.slot s).pr {σ}).Stable (b.vHi s) := S.tie.split s b.fine_hi.good σ
  have he : (h.board s).pr {σ} = ((S.slot s).pr {σ}).intervalMap _ _ _ _ lo hi :=
    h.pr_interval s σ
  have aux {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] (A : W.Bundle)
      (L N : A.obj.Cut) (le : L ≤ N) (hl : A.Good L) (hn : A.Good N)
      {g : Stage.Obj.Hom A.obj A.obj} (dl : g.Stable L) (dn : g.Stable N) (ha : A.Integral A g) :
      (WcInterval.interval A L N le hl hn).Integral (WcInterval.interval A L N le hl hn)
        (g.intervalMap L N L N dl dn) := by
    unfold Stage.Obj.Hom.intervalMap WcInterval.interval
    exact (WC.Bundle.Fee.quotMap _ _ _ _ ha dl).subMapWith _ _ _ _ _
  have z := aux (apart S b.H s (b.a+w)) _ _ (b.vLe s)
    ((WC.Bundle.good_modify _).mpr ((WC.Bundle.good_modify _).mpr
      ((plate_good_can (S.slot s) _).mpr (b.good_vLo s))))
    ((WC.Bundle.good_modify _).mpr ((WC.Bundle.good_modify _).mpr
      ((plate_good_can (S.slot s) _).mpr (b.good_vHi s)))) lo hi H
  change ((h.board s).sep w).Fee ((h.board s).sep w) ((h.board s).pr {σ}) 0
  erw [he]
  exact z

theorem rename_send {X : S.tape.Cut} (k : Op.Good D.n f)
    (hw : v + Op.cost D.n f ≤ w) (h : b.Respects e)
    (hx : S.tape.Stable (opRename e f) X) :
    (S.send (opRename e f) (b.a+v) (b.a+w)).map (S.tape.sec b.H X (b.a+v)) ≤
      S.tape.sec b.H X (b.a+w) := by
  have c : b.a+v + Op.cost D.n (opRename e f) ≤ b.a+w := by
    rw [cost_opRename e h.inj]; exact b.shift_cost hw
  have r := Good.opRename e h.inj k
  exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans
    (S.tape_valid.sol_act r (resp_stable_rename h (OpExt.Good.rat k)) c))
    ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (tape_map_sat_le S.tape S.tape_valid r c hx))

theorem integral_send (k : Op.Good D.n f)
    (hw : v + Op.cost D.n f ≤ w) (h : b.Respects e) :
    (stock b v).Integral (stock b w) (b.send (opRename e f) v w) := by
  have c : b.a+v + Op.cost D.n (opRename e f) ≤ b.a+w := by
    rw [cost_opRename e h.inj]; exact b.shift_cost hw
  have z := S.send_integral (Good.opRename e h.inj k) c
  have lo := rename_send k hw h (resp_stable_rename_lo h (OpExt.Good.rat k))
  have hi := rename_send k hw h (resp_stable_rename_hi h (OpExt.Good.rat k))
  rw [send, homPatch_eq lo hi]
  unfold Stage.Obj.Hom.intervalMap stock WcInterval.interval
  exact (WC.Bundle.Fee.quotMap _ _ _ _ z lo).subMapWith _ _ _ _ _

theorem ev_send (k : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (b.ev s w).comp (b.send (opRename e f) v w) =
      ((h.board s).vert f).comp (b.ev s v) := by
  have c : b.a+v + Op.cost D.n (opRename e f) ≤ b.a+w := by
    rw [cost_opRename e h.inj]; exact b.shift_cost hw
  have hr := OpExt.Good.rat k
  rw [ev, send, comp_homPatch (b.ev_denom s w) (b.ev_numer s w)
    (rename_send k hw h (resp_stable_rename_lo h hr)) (rename_send k hw h (resp_stable_rename_hi h hr)),
    S.ev_send s (Good.opRename e h.inj k) c]
  exact (comp_homPatch (stable_vLo s (T := scriptLift D f) (fun _ => hr) h)
    (stable_vHi s (T := scriptLift D f) (fun _ => hr) h) (b.ev_denom s v) (b.ev_numer s v)).symm

end Respects


namespace Respects
open ShaOpsAccessProof (boardFlow board_stable_red board_stable_top flow_idx_shift_one flow_shift_le flow_sends_shift flow_shift_add flow_shift_zero)

theorem shift_ind (h : b.Respects e) (u : ShaAvImpossibleV1.FinPlace D.K)
    (d : ℝ) (L : ((S.slot s).loc u).Lat) :
    (boardFlow (h.board s) u).shift d (b.ind s u L) =
      b.ind s u ((boardFlow (S.slot s).toBoard u).shift d L) := by
  let F := boardFlow (h.board s) u
  let G := boardFlow (S.slot s).toBoard u
  have send (x : ℝ) (M : ((S.slot s).loc u).Lat) :
      (F.act x).Sends (b.ind s u M) (b.ind s u (G.shift x M)) := by
    apply sends_patch s h (ShaOpsAccessProof.script_bop_rat_pow D u.1 x)
    rw [scriptRename_pow]
    exact flow_sends_shift G x M
  refine le_antisymm ((flow_shift_le F).mpr (send d L)) ?_
  intro y hy
  change F.act (-d) y ∈ b.ind s u L
  have k := send (-d) (G.shift d L) hy
  rw [← flow_shift_add, neg_add_cancel, flow_shift_zero] at k
  exact k


private theorem red_interval {W : WC (scriptWt D)} [W.Sound] (A : W.Bundle)
    (L N : A.obj.Cut) (dn : L ≤ N) (hl : A.Good L) (hn : A.Good N)
    (u) (Y : (L.interval N).Cut) :
    (WcInterval.interval A L N dn hl hn).red u Y =
      (A.red u L).intervalSub (A.red u N) (A.red_mono u dn)
        (A.red u (L.pre N Y))
        (A.red_mono u (L.le_pre N dn Y)) (A.red_mono u (L.pre_le N Y)) := by
  let Z := L.proj.comap ((L.proj.map N).incl.map Y)
  have hz : Z = L.pre N Y := WcInterval.comap_map_interval dn Y
  change (A.red u L).intervalSub (A.red u N) (A.red_mono u dn)
    (A.red u Z) (A.red_mono u (by rw [hz]; exact L.le_pre N dn Y))
      (A.red_mono u (by rw [hz]; exact L.pre_le N Y)) = _
  simp only [hz]

theorem cal_board (h : b.Respects e) {Y : (b.spanObj s).Cut}
    (hc : (S.slot s).Cal ((b.vLo s).pre (b.vHi s) Y)) :
    (h.board s).Cal Y := by
  have st : (h.board s).Stable Y := by
    intro q x
    have k := ShaOpsAccessProof.script_bop_rat_pow D q x
    change (homPatch (b.vLo s) (b.vHi s) (b.vLo s) (b.vHi s)
      ((S.slot s).act (scriptRename D e (scriptLift D (scriptPow D q x))))).map Y ≤ Y
    erw [homPatch_eq (stable_vLo s k h) (stable_vHi s k h), Stage.Obj.Hom.interval_map_le,
      scriptRename_pow]
    exact hc.stable q x
  refine ⟨st, fun u => ⟨boardFlow (h.board s) u, fun _ => rfl, ?_⟩⟩
  let L := (S.slot s).base u
  have a := Core.cal_idx (S.slot s).toBoard hc u L
  have c := Core.cal_idx (S.slot s).toBoard (Core.cal_view s b.fine_lo.good) u L
  rw [← flow_idx_shift_one _ (board_stable_red (h.board s) u st) (b.ind s u L), shift_ind s h]
  change ((b.span s 0).red u Y).idx _ _ = _
  unfold span ind
  erw [red_interval, Tower.Sub.idx_intervalSub, a, c, Cut.len_pre,
    inf_eq_right.mpr (b.vLe s), mul_add]
  exact add_sub_cancel_right ..

theorem cal_branch (h : b.Respects e) (σ : D.Br) (hx : b.Good X) :
    (h.board s).Cal ((h.action s).branch σ (b.view s X)) := by
  classical
  apply cal_board s h
  rw [BAction.branch, pr_interval]
  erw [Stage.Obj.Hom.pre_map, inf_eq_right.mpr (b.vLe s), b.pre_view s hx]
  have ort := Core.cold_ortho S s
  let U := b.vLo s ⊔ (S.slot s).branch σ (S.view s X)
  have eq (τ : D.Br) : (S.slot s).branch τ U =
      if τ = σ then (S.slot s).branch σ (S.view s X) else (S.slot s).branch τ (b.vLo s) := by
    unfold U BAction.branch
    rw [Stage.Obj.Hom.map_sup, ← Stage.Obj.Hom.comp_map]
    by_cases e' : τ = σ
    · subst τ
      have E : ((S.slot s).pr {σ}).comp ((S.slot s).pr {σ}) = (S.slot s).pr {σ} := ort.sq σ
      rw [if_pos rfl, E, sup_eq_right.mpr (Stage.Obj.Hom.map_mono _
        ((core_view_le_view S s b.fine_lo.good hx.cut).mpr hx.lo))]
    · have E : ((S.slot s).pr {τ}).comp ((S.slot s).pr {σ}) = 0 := ort.mul e'
      rw [if_neg e', E, Stage.Obj.Hom.zero_map, sup_bot_eq]
  apply Core.cal_split s U
  · intro q x
    unfold U
    rw [Stage.Obj.Hom.Stable, Stage.Obj.Hom.map_sup]
    exact sup_le_sup (core_stable_view S s b.fine_lo.good q x) ((S.tie.cal_branch s σ hx.cut).stable q x)
  · intro τ
    rw [eq]
    split
    · exact le_sup_right
    · exact le_trans (S.tie.split s b.fine_lo.good τ) le_sup_left
  · intro τ
    rw [eq]
    split
    · exact S.tie.cal_branch s σ hx.cut
    · exact S.tie.cal_branch s τ b.fine_lo.good

theorem calibrated (h : b.Respects e) : (h.board s).Cal ⊤ := by
  apply cal_board s h
  erw [Cut.pre_top]
  exact Core.cal_view s b.fine_hi.good

end Respects

structure SlotLaws (h : b.Respects e) : Prop where
  rank_vert (s : S.menu) {T : D.R} : Op.Pure T → Op.Rat D.n T →
    len ((h.action s).vert T).range = (b.spanObj s).vol * Op.rank T


namespace SlotLaws
variable {h : b.Respects e} (L : SlotLaws h)
include L

theorem mass_width (w w' : ℝ) :
    (b.span s w').mass = (b.span s w).mass + (w'-w) * (s.val.rate * (b.spanObj s).vol) := by
  erw [span, span, WcInterval.mass_interval, WcInterval.mass_interval, b.span_vol, vHi, vLo,
    price_view_width S s b.fine_hi.good (Core.cal_view s b.fine_hi.good) (b.good_vHi s) b.H (b.a+w) (b.a+w'),
    price_view_width S s b.fine_lo.good (Core.cal_view s b.fine_lo.good) (b.good_vLo s) b.H (b.a+w) (b.a+w'),
    ← ShaOpsAccessProof.stamp_rate_mul s.val, mass, wt]
  ring

theorem fee_id (w w' : ℝ) : (b.span s w).Fee (b.span s w') (b.spanObj s).id
    (max (w-w') 0 * (s.val.rate * (b.spanObj s).vol)) := by
  have hot {x y : ℝ} (hxy : x ≤ y) :
      (b.span s x).Fee (b.span s y) (b.spanObj s).id 0 := by
    have j := Respects.integral_vert s h (f := 1) OpExt.good_one (script_wc_one hxy)
    rw [baction_vert_one (h.board s).toBAction] at j
    exact j
  rcases le_total w w' with k | k
  · rw [max_eq_right (sub_nonpos.mpr k), zero_mul]
    exact hot k
  · have j := WC.Bundle.Fee.inverse (g := (b.spanObj s).id) (hot k)
      (fun _ => rfl) (fun _ => rfl)
    rw [L.mass_width s w' w, add_sub_cancel_left, zero_add] at j
    rwa [max_eq_left (sub_nonneg.mpr k)]

end SlotLaws

namespace Respects
variable (h : b.Respects e) (L : SlotLaws h)

abbrev slot (h : b.Respects e) (L : SlotLaws h) (s : S.menu) : Plate D S.W s.val where
  toBoard := h.board s
  calibrated := calibrated s h
  fee_id := L.fee_id s
  fee_pow q w w' d hd hw := integral_vert s h (op_good_qpow q hd).1 (script_wc_pow q hd hw)
  pow_other u q hq d := by
    change Tower.Hom.Sends _ (b.ind s u (basesWithFull S b.H s u)) (b.ind s u (basesWithFull S b.H s u))
    apply h.sends_patch s (ShaOpsAccessProof.script_bop_rat_pow D q d) u
    rw [scriptRename_pow]
    exact b.sends_power s u q d ((S.slot s).pow_other u hq d)
  le_enf u := Tower.Sub.intervalLat_mono _ _ _ (adjustFixed_mono S b.H s u ((S.slot s).le_enf u))
  ram u := by
    change (b.ind s u (enfs S b.H s u)).down _ ≤ b.ind s u (basesWithFull S b.H s u)
    rw [ind, ← Tower.Sub.intervalLat_down, enfs, ← adjust_down]
    exact Tower.Sub.intervalLat_mono _ _ _ (adjustFixed_mono S b.H s u ((S.slot s).ram u))

theorem branches (H : BranchMaps (S.slot s)) : BranchMaps (h.slot L s) := by
  have aux {T : D.Bop} {u : ShaAvImpossibleV1.FinPlace D.K}
      (hi : ∀ br, Op.IntegralAt (D.emb (VPlaceRep u.2) br) (T br)) (br : D.Br) :
      Op.IntegralAt (D.emb (VPlaceRep u.2) br) (scriptRename D e T br) :=
    scriptBopIntegralAtFixed_rename (D := D) (T := T) (u := VPlaceRep u.2) hi h.inj br
  exact {
    enf_maps k u hi := sends_rename s k u h (H.enf_maps (scriptBopRat_rename k h.inj) u
      (aux (u := u) hi))
    base_maps k u hi bc := sends_rename s k u h (H.base_maps (scriptBopRat_rename k h.inj) u
      (aux (u := u) hi) (scriptBopBlockConst_rename bc))
  }
theorem full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D (h.slot L s) := by
  have base := S.full s
  have branch := branches s h L ⟨base.enf_maps, base.base_maps⟩
  exact ⟨L.rank_vert s, fun k _ _ hw => integral_vert s h k hw, integral_pr s h,
    branch.enf_maps, branch.base_maps⟩

end Respects



section Radix
open Function
private theorem cab_exists_long (C : CabinetFull D) (w : ℝ) : ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by
    have hpos : (0 : ℝ) < (Stamp.long n).toBand.ell := (Stamp.long n).toBand.ell_pos
    change w ≤ (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1)
    rw [div_one, Real.log_exp]
    linarith⟩

private theorem cab_ev_ext (C : CabinetFull D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

private theorem cab_ev_send_apply (C : CabinetFull D) (s : C.menu) {f : D.R}
    (hf : Op.Good D.n f) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

private theorem cab_send_mul (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg).1 (script_wc_mul hf hg hv hu),
      Stage.Obj.Hom.comp_apply, cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

private theorem cab_send_inj_of (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    (hi : ∀ s, Injective ((C.slot s).vert f)) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

private theorem cab_send_pow_inj (C : CabinetFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd).1
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

private theorem cab_send_one_inj (C : CabinetFull D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C OpExt.good_one
    (fun s => by rw [baction_vert_one (C.slot s).toBAction]; exact injective_id)
    (script_wc_one hw)

private theorem cab_send_comp_one (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf OpExt.good_one hv (script_wc_one hu), mul_one]

private theorem cab_one_comp_send (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C OpExt.good_one hf (script_wc_one hv) hu, one_mul]

variable (b) (q : Nat.Primes) {d : ℝ}

private theorem overlap_le (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 (b.a+d) (b.a+w)).map (numer b d) ⊓
      (S.send (scriptPow D q d) (b.a+v) (b.a+w)).map (numer b v) ≤
        (S.send (scriptPow D q d) b.a (b.a+w)).map (S.tape.sec b.H b.hi b.a) := by
  have hx : b.a+d ≤ b.a+w := by linarith
  have hy : b.a ≤ b.a+v := by linarith
  have hz : b.a+v+d ≤ b.a+w := by linarith
  have digit (a c : ℝ) (he : c - d = a) :
      (S.tape.digit q d c).ker = (S.send (scriptPow D q d) a c).range := by
    rw [S.tape_valid.digit_ker q hd, he]
  have hc : (S.send 1 b.a (b.a+v)).comap (numer b v) = S.tape.sec b.H b.hi b.a := by
    unfold numer TapeFull.sec
    rw [Stage.Obj.Hom.comap_inf, S.tape_valid.prefixClosed_sol b.H hy,
      S.tape_valid.comap_sat_scalar OpExt.good_one (script_scalar_one D) (one_ne D) (script_wc_one hy)]
  intro x hx'
  obtain ⟨⟨y, _, hxy⟩, ⟨z, hz', hxz⟩⟩ := hx'
  have hy' : y ∈ (S.tape.digit q d (b.a+d)).ker := by
    rw [← S.tape_valid.digit_prefix q d hx]
    change S.tape.digit q d (b.a+w) (S.send 1 (b.a+d) (b.a+w) y) = 0
    erw [hxy]
    change x ∈ (S.tape.digit q d (b.a+w)).ker
    rw [digit (b.a+v) _ (by linarith)]
    exact Stage.Obj.Hom.mem_range.mpr ⟨z, hxz⟩
  rw [digit b.a _ (by ring)] at hy'
  obtain ⟨u, _, rfl⟩ := hy'
  have h1 := cab_one_comp_send S.toCabinetFull (f := scriptPow D q d)
    (op_good_qpow q hd).1 hx (script_wc_pow q hd le_rfl (w := b.a))
  have h2 := cab_send_comp_one S.toCabinetFull (f := scriptPow D q d)
    (op_good_qpow q hd).1 (script_wc_pow q hd hz) hy
  have hu : S.send (scriptPow D q d) b.a (b.a+w) u = x :=
    (DFunLike.congr_fun h1 u).symm.trans hxy
  refine ⟨u, ?_, hu⟩
  rw [← hc]
  have hz'' : S.send 1 b.a (b.a+v) u = z :=
    cab_send_pow_inj S.toCabinetFull q hd hz ((DFunLike.congr_fun h2 u).trans (hu.trans hxz.symm))
  exact (show S.send 1 b.a (b.a+v) u ∈ numer b v by rwa [hz''])

private theorem pre_mass_le (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (stockObj b d).vol + (stockObj b v).vol + len (denom b w) ≤
      len ((S.send 1 (b.a+d) (b.a+w)).map (numer b d) ⊔
        (S.send (scriptPow D q d) (b.a+v) (b.a+w)).map (numer b v)) := by
  have hi := len_mono (overlap_le b q hd hv hw)
  have val := len_val ((S.send 1 (b.a+d) (b.a+w)).map (numer b d))
    ((S.send (scriptPow D q d) (b.a+v) (b.a+w)).map (numer b v))
  have den (y : ℝ) (hy : 0 ≤ y) :
      len (denom b y) = S.tape.deg b.H b.lo + (b.a+y) * len b.lo :=
    tape_len_sec_opt S.tape S.tape_valid b.H b.opt_lo (by linarith)
  have num (y : ℝ) : len (numer b y) = (stockObj b y).vol + len (denom b y) := by
    rw [stockObj, Cut.vol_interval, gap, inf_eq_right.mpr (denom_le b y), sub_add_cancel]
  rw [Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith)),
    TapeExtra.tape_opt_sec_eq S.tape S.tape_valid b.opt_hi (by linarith [b.δ_nonneg]),
    ← TapeExtra.tape_opt_sec_eq S.tape S.tape_valid b.opt_lo le_rfl,
    tape_len_sec_opt S.tape S.tape_valid _ b.opt_lo le_rfl] at hi
  rw [Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (by linarith)),
    Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith)),
    num d, num v, den d hd, den v hv] at val
  rw [den w (by linarith)]
  linear_combination hi - val + len b.lo * hw

private theorem disjoint_of_mass {C : Stage} [C.Full] {U V Z : C.Obj} (f : Stage.Obj.Hom U Z)
    (g : Stage.Obj.Hom V Z) (h : U.vol + V.vol ≤ len (f.range ⊔ g.range)) :
    f.range ⊓ g.range = ⊥ := by
  have k : len f.range + len g.range ≤ U.vol + V.vol :=
    (add_le_add_left (f.len_map_le ⊤) _).trans (add_le_add_right (g.len_map_le ⊤) _)
  refine len_eq_zero.mp (le_antisymm ?_ (len_nonneg _))
  linarith [len_val f.range g.range]

theorem radix (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (b.send 1 d w).range ⊓ (b.send (scriptPow D q d) v w).range = ⊥ := by
  apply disjoint_of_mass
  suffices (stockObj b d).vol + (stockObj b v).vol + len (numer b w ⊓ denom b w) ≤
      len ((b.send 1 d w).range ⊔ (b.send (scriptPow D q d) v w).range) + len (numer b w ⊓ denom b w) from
    le_of_add_le_add_right this
  have h := pre_mass_le b q hd hv hw
  have e := Cut.len_pre (denom b w) (numer b w)
    ((b.send 1 d w).range ⊔ (b.send (scriptPow D q d) v w).range)
  rw [← e, inf_eq_right.mpr (denom_le b w)]
  refine h.trans (len_mono ?_)
  rw [Cut.pre_sup, b.send_eq OpExt.good_one (script_scalar_one D) (script_wc_one (by linarith : d ≤ w)),
    b.send_eq (f := scriptPow D q d) (op_good_qpow q hd).1 (script_scalar_pow D q d)
      (script_wc_pow q hd (by linarith : v+d ≤ w)),
    Stage.Obj.Hom.pre_range, Stage.Obj.Hom.pre_range]
  exact sup_le_sup le_sup_right le_sup_right

end Radix


structure Rack (h : b.Respects e) : Prop extends SlotLaws h where
  integral_ev (s : S.menu) (w : ℝ) : (stock b w).Integral (b.span s w) (b.ev s w)
variable {h : b.Respects e}

namespace Respects

theorem rack (h : b.Respects e) (L : SlotLaws h)
    (hp : ∀ s : S.menu, ∀ w, Ready.PassEv S b.H s w) : Rack h where
  toSlotLaws := L
  integral_ev s w := b.integral_ev s w (hp s _)

end Respects

namespace Rack
variable (r : Rack h)

abbrev cabinet (r : Rack h) : CabinetFull D where
  W := S.W
  menu := S.menu
  slot := h.slot r.toSlotLaws
  full s := Respects.full s h r.toSlotLaws
  V := stock b
  neutral := semistable_stock b
  ev := b.ev
  ev_integral := r.integral_ev
  surj s := ⟨_, b.surj s le_rfl⟩
  inj s := inj s b
  send f := b.send (opRename e f)
  send_integral k _ _ hw := Respects.integral_send k hw h
  ev_send s _ k _ _ hw := Respects.ev_send s h k hw
  radix q d v w hd hv hw := by
    rw [opRename_one, show opRename e (scriptPow D q d) = scriptPow D q d from
      opRename_pure e (OpExt.pure_scalar _)]
    exact b.radix q hd hv hw
  res := b.res
  rhot := b.rhot
  res_ev := b.res_ev
  res_act k _ hr := Respects.res_act h k hr
  rsync {s t} k w w' u := b.sync_patch s t w w' u (fine_res b.fine_lo k).le
    (fine_res b.fine_hi k).le (S.rsync k (b.a+w) (b.a+w') u)
  rhot_base {s t} k u := towerPatch_sends _ _
    ((S.rsync k 0 0 u).carries (fine_res b.fine_lo k).le)
    ((S.rsync k 0 0 u).carries (fine_res b.fine_hi k).le)
    (ChargedSlot.Valid.rhot_bases b.valid k u)
  rhot_enf {s t} k u := towerPatch_sends _ _
    ((S.rsync k 0 0 u).carries (fine_res b.fine_lo k).le)
    ((S.rsync k 0 0 u).carries (fine_res b.fine_hi k).le)
    (ChargedSlot.Valid.rhot_enfs b.valid k u)

theorem deg_le_mass (X : (b.spanObj s).Cut) :
    ((r.cabinet.slot s).can s.val.width).deg X ≤
      ↑(r.cabinet.ordinary s + b.δ * s.val.nu * b.mass) := by
  have i := ShaOpsAccessProof.plate_integral_id (r.cabinet.slot s)
    (show s.val.width ≤ s.val.width + b.δ from le_add_of_nonneg_right b.δ_nonneg)
  have hmap := WC.Bundle.Integral.map_inj' i (fun _ _ hh => hh) X
  erw [Stage.Obj.Hom.id_map] at hmap
  refine (hmap.trans (ShaOpsAccessProof.cabinet_deg_le_mass r.cabinet s _
    (b.surj s le_rfl) X)).trans_eq ?_
  apply congrArg
  rw [ShaOpsAccessProof.plate_mass_width _ s.val.width,
    ShaOpsAccessProof.plate_capacity_eq, CabinetFull.ordinary,
    show (r.cabinet.slot s).obj.vol = _ from b.span_vol s, ← ShaOpsAccessProof.stamp_rate_mul s.val]
  ring

theorem fee_lb (f : Fee D) : -(b.δ * f.slot.nu * b.mass) ≤ r.cabinet.fee f := by
  by_cases hf : f.Valid r.cabinet.menu
  · let z : r.cabinet.menu := ⟨_,hf.mem⟩
    rw [CabinetFull.fee, dif_pos hf]
    cases hp : f.probe with
    | none => exact ordinary_lb_of_deg z (deg_le_mass z r)
    | some p => exact extra_lb_of_deg z p (deg_le_mass z r)
  · rw [fee_invalid_eq_zero hf]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg b.δ_nonneg
      (ShaOpsAccessProof.stamp_nu_pos f.slot).le) (mass_nonneg b))

theorem ordinary_le : r.cabinet.ordinary s ≤
    potFull S b.H s none b.hi - potFull S b.H s none b.lo := by
  change (b.span s s.val.width).mass ≤ _
  erw [span, WcInterval.mass_interval, vHi, vLo, potFull, potFull,
    price_view_width S s b.fine_hi.good (Core.cal_view s b.fine_hi.good) (b.good_vHi s) b.H s.val.width (b.a+s.val.width),
    price_view_width S s b.fine_lo.good (Core.cal_view s b.fine_lo.good) (b.good_vLo s) b.H s.val.width (b.a+s.val.width)]
  have hn := mul_nonpos_of_nonneg_of_nonpos (ShaOpsAccessProof.stamp_nu_pos s.val).le
    (binFine_score_nil_nonpos (fine_high b))
  simp only [score, List.nil_append, wt] at hn
  linarith only [hn]


theorem ind_clips_le (p : FeeProbe D) (u) :
    b.ind s u (clipsFull S b.H s p u) ≤ r.cabinet.shrink s p u := by
  have sub : b.ind s u (clipsFull S b.H s p u) ≤ (r.cabinet.slot s).base u :=
    Tower.Sub.intervalLat_mono _ _ (b.rLe s u) (clipsFixed_le S b.valid.active s p u)
  by_cases hu : ShaAvCoarseV1.Unram D.K u.1
  · rw [CabinetFull.shrink, if_pos (ShaOpsAccessProof.plate_enf_eq _ hu)]
    exact sub
  intro x hx
  refine (mem_shrink_iff (C := r.cabinet) s p u).mpr ⟨sub hx, fun T k => ?_⟩
  have ok := p.okExtra T k
  have hr : scriptBopRat D T := fun i => OpExt.Good.rat (ok i).1
  have z : ((S.slot s).hot u (scriptRename D e T)).Sends (clipsFull S b.H s p u)
      (basesWithFull S b.H s u) := by
    rw [scriptRename_pure D e (fun i => (ok i).2), clipsFull, if_neg hu,
      basesWithFixed_ram S b.valid.active s hu]
    exact fun _ hy => ((mem_shrink_iff (C := S.toCabinetFull) s p u).mp hy).2 T k
  exact Respects.sends_patch s h hr u z hx

theorem deg_ind_clips_le (p : FeeProbe D) (w : ℝ) (X : (b.spanObj s).Cut) :
    (clippedFull S b.H s p (b.a+w)).deg ((b.vLo s).pre (b.vHi s) X) +
      ↑(-(clippedFull S b.H s p (b.a+w)).price (b.vLo s)) ≤
      (r.cabinet.shrunk s p w).deg X := by
  have hf : ∀ᶠ u in cofinite, b.ind s u (clipsFull S b.H s p u) = (r.cabinet.shrunk s p w).base u := by
    filter_upwards [clipsFull_fin S b.H s p, basesWithFull_fin S b.H s,
      r.cabinet.shrink_fin s p] with u hu ku eu
    change b.ind s u _ = r.cabinet.shrink s p u
    rw [eu]
    exact congrArg (b.ind s u) (hu.trans ku.symm)
  have k := WC.Bundle.Integral.map_inj' (WC.Bundle.integral_shrink (r.cabinet.shrunk s p w)
    _ hf (ind_clips_le s r p)) (fun _ _ a => a) X
  erw [Stage.Obj.Hom.id_map] at k
  erw [← WcInterval.deg_interval _ _ _ (b.vLe s)
    ((good_clippedFixed S b.H s p (b.a+w)).mpr (b.good_vLo s))
    ((good_clippedFixed S b.H s p (b.a+w)).mpr (b.good_vHi s))]
  exact k


private theorem good_probe (S : FoldedSqFull D) (s : S.menu) (p : FeeProbe D) :
    ((S.slot s).can 0).Good (S.probe s p) :=
  (WC.Bundle.good_modify _).mp (ShaOpsAccessProof.cabinet_good_shrunk_probe S.toCabinetFull s p 0)

def PartProbe (r : Rack h) (s : S.menu) (p : FeeProbe D) : Prop :=
  (b.vLo s).part (b.vHi s) (S.probe s p) = r.cabinet.probe s p


theorem resizes (t : S.menu) (ht : t.val.Thin s.val) :
    len ((r.cabinet.res s t).map ⊤) =
      len (⊤ : (r.cabinet.slot s).obj.Cut) * (t.val.width / s.val.width) := by
  have hs : Function.Surjective (b.res s t) := by
    intro y
    obtain ⟨x, hx⟩ := b.surj t le_rfl y
    exact ⟨_, (DFunLike.congr_fun (b.res_ev ht _) x).trans hx⟩
  change len ((b.res s t).map ⊤) = (b.spanObj s).vol * _
  rw [Stage.Obj.Hom.map_top, Stage.Obj.Hom.range_eq_top.mpr hs]
  change (b.spanObj t).vol = _
  rw [b.span_vol, b.span_vol]
  field_simp [(ShaOpsAccessProof.stamp_width_pos s.val).ne']

theorem part_probe (p : FeeProbe D)
    (hi : (b.vLo s).part (b.vHi s) (S.probe s p) ≤ r.cabinet.probe s p)
    (hl : ∀ X, X = b.lo ∨ X = b.hi →
      len (S.probe s p ⊓ S.view s X) = len (S.view s X) * probeKeepExact p S.menu s.val)
    (hk : len (r.cabinet.probe s p) = (b.spanObj s).vol * probeKeepExact p S.menu s.val) :
    r.PartProbe s p := by
  apply eq_of_len_eq hi
  erw [Cut.len_part, gap, inf_comm _ (S.probe s p), inf_assoc,
    inf_eq_right.mpr (b.vLe s), hk, b.span_vol, vHi, vLo,
    hl _ (.inr rfl), hl _ (.inl rfl), core_len_view S s b.fine_hi.good,
    core_len_view S s b.fine_lo.good, mass, wt]
  ring

theorem pre_probe (p : FeeProbe D) (hp : r.PartProbe s p) :
    (b.vLo s).pre (b.vHi s) (r.cabinet.probe s p) =
      b.vLo s ⊔ (S.probe s p ⊓ b.vHi s) := by
  unfold PartProbe at hp
  erw [← hp, Cut.pre_part, inf_eq_right.mpr (b.vLe s), inf_comm]

theorem price_clips_le (p : FeeProbe D) (hp : r.PartProbe s p) (w : ℝ) :
    (clippedFull S b.H s p (b.a+w)).price (S.probe s p ⊓ b.vHi s) -
      (clippedFull S b.H s p (b.a+w)).price (S.probe s p ⊓ b.vLo s) ≤
      (r.cabinet.shrunk s p w).price (r.cabinet.probe s p) := by
  let A := clippedFull S b.H s p (b.a+w)
  have xl : A.Good (b.vLo s) := (good_clippedFixed S b.H s p _).mpr (b.good_vLo s)
  have xh : A.Good (b.vHi s) := (good_clippedFixed S b.H s p _).mpr (b.good_vHi s)
  have xp : A.Good (S.probe s p) := (good_clippedFixed S b.H s p _).mpr (good_probe S s p)
  have j := WC.Bundle.supermod' A (b.vLo s) (S.probe s p ⊓ b.vHi s)
  erw [inf_left_comm,inf_eq_left.mpr (b.vLe s),xl.price,(xp.inf xh).price,(xp.inf xl).price,
    (xl.sup (xp.inf xh)).price,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at j
  have k := deg_ind_clips_le s r p w (r.cabinet.probe s p)
  erw [pre_probe s r p hp,(ShaOpsAccessProof.cabinet_good_shrunk_probe r.cabinet s p w).price,
    (xl.sup (xp.inf xh)).price,← WithBot.coe_add,WithBot.coe_le_coe] at k
  dsimp only [A] at j
  linarith only [j,k]

theorem extra_le (p : FeeProbe D) (hp : r.PartProbe s p)
    (hc : ∀ X, X = b.lo ∨ X = b.hi → (S.slot s).Cal (S.probe s p ⊓ S.view s X))
    (hl : ∀ X, X = b.lo ∨ X = b.hi →
       len (S.probe s p ⊓ S.view s X) = len (S.view s X) * probeKeepExact p S.menu s.val) :
    r.cabinet.extra s p ≤ potFull S b.H s (some p) b.hi - potFull S b.H s (some p) b.lo := by
  have hn := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
    (sub_nonneg.mpr (FeeProbeFixed.probeKeepExact_le_one p S.menu s.val))
    (ShaOpsAccessProof.stamp_nu_pos s.val).le) (binFine_score_nil_nonpos (fine_high b))
  simp only [score, List.nil_append, wt] at hn
  have j := price_clips_le s r p hp s.val.width
  have e : r.cabinet.ordinary s = (b.span s s.val.width).mass := rfl
  erw [potFixed_shift S s b.H p b.fine_hi.good (Core.cal_view s b.fine_hi.good) (b.good_vHi s) (good_probe S s p)
      (hc _ (.inr rfl)) (hl _ (.inr rfl)) b.a,
    potFixed_shift S s b.H p b.fine_lo.good (Core.cal_view s b.fine_lo.good) (b.good_vLo s) (good_probe S s p)
      (hc _ (.inl rfl)) (hl _ (.inl rfl)) b.a,
    prongFull, prongFull, CabinetFull.extra, e, span, WcInterval.mass_interval]
  unfold vLo vHi at j ⊢
  linarith only [j,hn]

def Affordable (r : Rack h) : Prop := ∀ s : S.menu, ∀ p : FeeProbe D,
  r.cabinet.extra s p ≤ potFull S b.H s (some p) b.hi - potFull S b.H s (some p) b.lo

theorem fee_le_credit (hr : r.Affordable) (f : Fee D) : r.cabinet.fee f ≤ b.credit f := by
  by_cases hf : f.Valid S.menu
  · have hv : f.Valid r.cabinet.menu := hf
    rw [CabinetFull.fee, dif_pos hv, credit, FeeProbeFixed.phiFixed_eq_potFixed S b.H hf,
      FeeProbeFixed.phiFixed_eq_potFixed S b.H hf]
    cases f.probe with
    | none => exact ordinary_le ⟨_, hf.mem⟩ r
    | some p => exact hr ⟨_, hf.mem⟩ p
  · have hv : ¬ f.Valid r.cabinet.menu := hf
    rw [fee_invalid_eq_zero hv, credit, phiFull, phiFull, dif_neg hf, dif_neg hf, sub_self]

end Rack

end Conjectures.Bsd.ShaOpsSweetspotV2.BinFull

end

end FR07bBinRack
