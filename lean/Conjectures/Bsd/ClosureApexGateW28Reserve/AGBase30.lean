import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_IPC_Box -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {s : P.W.Slot} {a b : D.Box} {x : D.Ticket} {s₀ : P.C.Slot}

@[simp] lemma slot_ticket (x : D.Tag s) : x.ticket.slot = s := rfl

lemma Tag.ticket_injective : Function.Injective (ticket (D := D) (s := s)) :=
  fun _ _ h => eq_of_heq (Ticket.mk.inj h).2

lemma Ticket.by_slot (x : D.Ticket) (e : x.slot = s) :
    ∃ y : D.Tag s, x = y.ticket := by cases e; exact ⟨_,rfl⟩

lemma Tag.cast_ticket {s t : P.W.Slot} (e : s = t) (x : D.Tag s) :
    (e ▸ x : D.Tag t).ticket = x.ticket := by cases e; rfl

lemma supplier_inj : Function.Injective P.supplier := by
  intro _ _ e; exact Option.some.inj (congrArg (·.stamp.source) e)

lemma supply_inj : Function.Injective P.supply.slot := by
  rintro (k|_) (k'|_) e
  · exact congrArg _ (supplier_inj (Catalog.Slot.key.inj e))
  · cases e
  · cases e
  · cases e; rfl

lemma not_owned_iff : ¬ owned s ↔ ∃ u, s = P.supply.slot u := by
  constructor
  · cases s with
    | aux a => exact fun _ => ⟨.aux a,rfl⟩
    | key t =>
      intro h
      obtain ⟨k,rfl⟩ := not_not.mp (show ¬¬t.Native from h)
      exact ⟨.key k,rfl⟩
  · rintro ⟨k|_,rfl⟩
    · exact fun h => h ⟨_,rfl⟩
    · exact id

lemma Ticket.Fresh.free (h : x.Fresh) : ¬ owned x.slot := by
  obtain ⟨_,_,rfl⟩ := h
  exact not_owned_iff.mpr ⟨_,rfl⟩

lemma Ticket.Fresh.origin {x : D.Tag (P.supply.slot s₀)} (h : x.ticket.Fresh) :
    ∃ z, x = D.buy s₀ z := by
  obtain ⟨_,z,e⟩ := h
  cases supply_inj (P := P) (congrArg Ticket.slot e)
  exact ⟨z,Tag.ticket_injective e⟩

lemma Ticket.Fresh.typed (R : D.Ready) (h : x.Fresh) : typed x.tag := by
  obtain ⟨k|_,z,rfl⟩ := h
  · exact R.issue_typed k z
  · trivial

lemma wrate_supply (s) : wrate (P.supply.slot s) = P.rate s := by cases s <;> rfl

lemma werr_supply (s) : werr (P.supply.slot s) = P.s.dust := by cases s <;> rfl

lemma toll_supply (s) : toll (P.supply.slot s) = P.cost s := by cases s <;> rfl

lemma tray_mono (h : a ⊆ b) (d) : tray a d ≤ tray b d := by
  rw [← Finset.union_sdiff_of_subset h]
  unfold tray; rw [Finset.sum_union Finset.disjoint_sdiff]
  exact Test.fst_le

@[simp] lemma tray_empty (d) : tray (∅ : D.Box) d = 0 := by simp [tray]

@[simp] lemma tray_singleton (x : D.Ticket) (d) : tray {x} d = tap x.sig d := by simp [tray]

lemma tray_union (h : Disjoint a b) (d) :
    tray (a ∪ b) d = tray a d + tray b d := Finset.sum_union h

lemma in_tray (h : x ∈ a) (d) : tap x.sig d ≤ tray a d := by
  simpa using tray_mono (Finset.singleton_subset_iff.mpr h) d

@[simp] lemma tray_stamp (a : D.Box) (d u) : (tray a d).stamp u = tray a u := by simp [tray]

@[simp] lemma tray_dil (a : D.Box) (d u) : (tray a d).dil u = tray a (u*d) := by simp [tray]

lemma sites_mono (h : a ⊆ b) : sites a ⊆ sites b := Finset.image_subset_image h

lemma site (h : x ∈ a) : x.loc ∈ sites a := Finset.mem_image_of_mem _ h

lemma box_dis (h : Disjoint (sites a) (sites b)) : Disjoint a b :=
  Finset.disjoint_left.mpr (fun _ l r => Finset.disjoint_left.mp h (site l) (site r))

@[simp] lemma sites_empty : sites (∅ : D.Box) = ∅ := by simp [sites]

@[simp] lemma sites_singleton (x : D.Ticket) : sites {x} = {x.loc} := by simp [sites]

@[simp] lemma sites_union (a b : D.Box) : sites (a ∪ b) = sites a ∪ sites b := Finset.image_union ..

namespace Supply

variable {r t : Finset E.Root}

lemma empty : Supply r (∅ : D.Box) := by constructor <;> simp

lemma single (h : x.Fresh) (m : x.loc ∉ r) : Supply r {x} := by constructor <;> simp [h,m]

lemma sub (g : Supply r b) (h : a ⊆ b) : Supply r a :=
  ⟨fun _ m => g.fresh _ (h m),g.inj.mono h,g.dis.mono_right (sites_mono h)⟩

lemma at_roots (g : Supply r a) (h : Disjoint t (sites a)) : Supply t a :=
  ⟨g.fresh,g.inj,h⟩

lemma mono (g : Supply t a) (h : r ⊆ t) : Supply r a :=
  g.at_roots (g.dis.mono_left h)

lemma union (g : Supply r a) (h : Supply r b) (d : Disjoint (sites a) (sites b)) :
    Supply r (a ∪ b) where
  fresh _ m := (Finset.mem_union.mp m).elim (g.fresh _) (h.fresh _)
  dis := by simp [g.dis,h.dis]
  inj := by
    rw [Finset.coe_union]
    rintro x (m|m) y (n|n) e
    · exact g.inj m n e
    · exact (Finset.disjoint_left.mp d (site m) (e.symm ▸ site n)).elim
    · exact (Finset.disjoint_right.mp d (site m) (e.symm ▸ site n)).elim
    · exact h.inj m n e

lemma sdiff (g : Supply r b) (h : a ⊆ b) : Disjoint (sites a) (sites (b \ a)) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,n,e⟩ := Finset.mem_image.mp hz'
  obtain ⟨iy,ny⟩ := Finset.mem_sdiff.mp n
  exact ny ((g.inj iy (h m) e).symm ▸ m)

lemma card (g : Supply r a) : (sites a).card = a.card := Finset.card_image_iff.mpr g.inj

end Supply
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Opens -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable (S : D.Stage) {a b : D.Box} {x : D.Ticket}

lemma ext {S T : D.Stage} (t : S.τ = T.τ) (b : S.box = T.box) (i : S.ink = T.ink) : S = T := by
  cases S; cases T; congr

lemma y_base (a) : tap D.y.sym ≤ S.base a := Test.fst_le

lemma y_foot : tap D.y.sym ≤ S.foot := Test.fst_le

@[simp] lemma base_stamp (a) : (S.base a).stamp 0 = S.base a := by simp [base]

@[simp] lemma base_dil (a d) : (S.base a).dil d = S.base a := by simp [base]

@[simp] lemma foot_stamp : S.foot.stamp 0 = S.foot := by simp [foot]

@[simp] lemma foot_dil (d) : S.foot.dil d = S.foot := by simp [foot]

@[simp] lemma base_empty : S.base ∅ = S.foot := by simp [base,foot]

@[simp] lemma base_all : S.base S.box = tap D.y.sym := by simp [base]

lemma base_le_base (h : a ⊆ b) : S.base b ≤ S.base a := add_le_add le_rfl (tray_mono (sdiff_le_sdiff_left h) _)

lemma base_le (a) : S.base a ≤ S.foot := by
  rw [← base_empty]
  exact S.base_le_base (Finset.empty_subset _)

lemma in_foot (m : x ∈ S.box) : tap x.sig ≤ S.foot := (in_tray m _).trans Test.snd_le

lemma in_base (m : x ∈ S.box) (n : x ∉ a) : tap x.sig ≤ S.base a :=
  (in_tray (Finset.mem_sdiff.mpr ⟨m,n⟩) _).trans Test.snd_le

lemma base_union (m : b ⊆ S.box) (d : Disjoint a b) :
    S.base (a ∪ b) + tray b = S.base a := by
  unfold base
  have f : S.box \ (a ∪ b) = (S.box \ a) \ b := by ext; simp; tauto
  have i : b ⊆ S.box \ a := fun _ v => Finset.mem_sdiff.mpr ⟨m v,Finset.disjoint_right.mp d v⟩
  rw [f, add_assoc, ← tray_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset i]

lemma restore (h : a ⊆ S.box) : S.base a + tray a = S.foot := by
  simpa using S.base_union h (show Disjoint ∅ a by simp)

lemma restore_one (m : x ∈ S.box) : S.base {x} + tap x.sig = S.foot := by
  simpa using S.restore (Finset.singleton_subset_iff.mpr m)

lemma slide_stamp (m : x ∈ S.box) (d) : (S.slide x d).stamp 0 = S.foot := by
  simp [slide,S.restore_one m]

@[simp] lemma plus_empty : S.plus ∅ = S := by simp [plus]

lemma plus_union (d : Disjoint a b) : S.plus (a ∪ b) = (S.plus a).plus b := by
  simp [plus, enlarge_union, Finset.union_assoc, Finset.card_union_of_disjoint d, add_assoc]

lemma plus_comm (a b) : (S.plus a).plus b = (S.plus b).plus a := by
  simp [plus, enlarge_comm, Finset.union_comm a, add_right_comm]

lemma τ_plus (a) : (S.plus a).τ = S.τ.enlarge (sites a) := rfl

lemma box_plus (a) : (S.plus a).box = S.box ∪ a := rfl

lemma base_shift (d : Disjoint S.box b) (n : Disjoint a b) :
    (S.plus b).base a = S.base a + tray b := by
  unfold base
  rw [box_plus, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint n.symm,
    tray_union (d.mono_left Finset.sdiff_subset), add_assoc]

lemma foot_shift (d : Disjoint S.box b) : (S.plus b).foot = S.foot + tray b := by
  simpa using S.base_shift d (show Disjoint ∅ b by simp)

lemma base_put (d : Disjoint S.box b) : (S.plus b).base (a ∪ b) = S.base a := by
  unfold base
  rw [box_plus]
  congr 2
  ext
  simp only [Finset.mem_sdiff, Finset.mem_union]
  grind [Finset.disjoint_left.mp d]

lemma opens (h : Supply S.τ.roots a) : S.Opens (S.plus a) := ⟨_,h,rfl⟩

lemma add_supply (h : Supply S.τ.roots b) (d : Disjoint (sites a) (sites b)) :
    Supply (S.plus a).τ.roots b :=
  h.at_roots (by rw [τ_plus, roots_enlarge]; simp [h.dis,d])

lemma opens_sub (h : Supply S.τ.roots b) (m : a ⊆ b) : (S.plus a).Opens (S.plus b) :=
  ⟨_,S.add_supply (h.sub Finset.sdiff_subset) (h.sdiff m),by
    rw [← plus_union _ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset m]⟩

variable {S} {T U : D.Stage}

lemma Safe.dis (g : S.Safe) (h : Supply S.τ.roots a) : Disjoint S.box a :=
  box_dis (h.dis.mono_left g.sites)

lemma Opens.refl : S.Opens S := ⟨∅,.empty,S.plus_empty.symm⟩

lemma Opens.sub (h : S.Opens T) : S.box ⊆ T.box := by
  obtain ⟨_,_,rfl⟩ := h; exact Finset.subset_union_left

lemma Opens.roots (h : S.Opens T) : S.τ.roots ⊆ T.τ.roots := by
  obtain ⟨_,_,rfl⟩ := h; exact left_sub ..

lemma Opens.trans (h : S.Opens T) (j : T.Opens U) : S.Opens U := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,j,rfl⟩ := j
  have d : Disjoint (sites a) (sites b) := j.dis.mono_left (right_sub ..)
  exact ⟨_,h.union (j.mono (left_sub ..)) d,(S.plus_union (box_dis d)).symm⟩

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Spectate -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {x : D.Ticket}

lemma buy_same (r : P.C.Slot) (z : E.Seat (D.raw r)) (t : ℝ) :
    tap (D.buy r z).sig t = tap (D.issue r z) t := by cases r <;> rfl

lemma Ticket.Fresh.raw (R : D.Ready) (h : x.Fresh) (t : ℝ) :
    tap x.loc.sym t ≤ tap x.sig t := by
  obtain ⟨s,z,rfl⟩ := h
  change _ ≤ tap (D.buy s z).sig t
  rw [buy_same]
  obtain ⟨r,e⟩ := R.issue_raw s z
  refine (z.to_root t).trans ?_
  rw [e]
  exact Test.exact_le.mpr fun _ _ a => congrArg r (a.eq le_rfl)

lemma Ticket.Fresh.live (R : D.Ready) (h : x.Fresh) (τ : E.Trace) :
    τ.Live (tap D.y.sym + tap x.loc.sym) x.sig := by
  obtain ⟨s,z,rfl⟩ := h
  change τ.Knows (tap (D.buy s z).sig) _
  rw [buy_same]
  exact (R.issue_live s z τ).up (Test.add_le.mpr
    ⟨(z.from_root _).trans Test.snd_le,Test.fst_le⟩)

lemma root_in {r : E.Root} {s : Finset E.Root} (m : r ∈ s) (d : ℝ) :
    tap r.sym d ≤ rootsTest s d :=
  Test.le_sum (T := fun x => tap x.sym d) m

variable {a : D.Box} {r : Finset E.Root} {τ : E.Trace}

namespace Supply

lemma raw (R : D.Ready) (h : Supply r a) (t) :
    rootsTest (sites a) t ≤ tray a t := by
  unfold rootsTest sites tray
  rw [Finset.sum_image h.inj]
  exact Finset.sum_le_sum (fun _ m => (h.fresh _ m).raw R _)

lemma knows (R : D.Ready) (h : Supply r a) (σ : E.Trace) :
    σ.Knows (tray a) (tap D.y.sym + rootsTest (sites a) 0) :=
  .sum fun _ m => ((h.fresh _ m).live R _).up (add_le_add le_rfl (root_in (site m) _))

lemma free (R : D.Ready) (h : Supply r a) (σ : E.Trace) :
    σ.May (tray a) (tap D.y.sym + rootsTest (sites a) 0) := by
  simpa using (h.knows R σ).may 0

lemma good (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) : (τ.enlarge (sites a)).Good (X + tray a) :=
  (g.enlarge (good_roots _ 0) h.dis).transfer
    (.add (.le Test.fst_le) ((h.knows R _).up (add_le_add y le_rfl)))
    (.le (add_le_add le_rfl (h.raw R _)))

lemma q (R : D.Ready) (h : Supply τ.roots a) {v X} (V : τ.Valid v X)
    (y : widen (tap D.y.sym) ≤ X) (W : (τ.enlarge (sites a)).Valid v (X + widen (tray a))) :
    (τ.enlarge (sites a)).q v (X + widen (tray a)) = τ.q v X := by
  have eq := V.spectate (good_roots _ 0) h.dis
  rw [rootsTest_stamp] at eq
  have U := V.enlarge ((good_roots _ 0).valid v) h.dis
  rw [← eq]
  apply le_antisymm
  · exact ((U.bid.freeW (h.free R _) (by rw [map_add]; exact add_le_add y le_rfl)).down
      (add_le_add Test.fst_le le_rfl)).bound W
  · exact U.mono W (add_le_add le_rfl (Test.widen_mono (h.raw R _)))

lemma price (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) (v) :
    (τ.enlarge (sites a)).q v (widen (X + tray a)) = τ.q v (widen X) := by
  rw [map_add]
  exact h.q R (g.valid v) (Test.widen_mono y)
    (by rw [← map_add]; exact (h.good R g y).valid v)

lemma p (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) :
    (τ.enlarge (sites a)).p (X + tray a) = τ.p X := by
  simpa using h.price R g y none

open Filter in
lemma gain (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) (v) :
    (τ.enlarge (sites a)).gain (X + tray a) v = τ.gain X v := by
  unfold Trace.gain
  unfold limUnder
  refine congrArg _ (Filter.map_congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s nn
  simp only [Trace.gap, Test.add_dil, tray_dil, mul_zero]
  have z : tap D.y.sym ≤ X.dil s := by simpa using Test.dil_mono _ nn y
  rw [h.p R (g.dil _) z, h.price R (g.dil _) z]

lemma step (R : D.Ready) (h : Supply τ.roots a) {A B} (g : τ.Ready A B)
    (y : tap D.y.sym ≤ order A B) :
    (τ.enlarge (sites a)).step A (B + tray a) = (τ.step A B).enlarge (sites a) := by
  have e : order A (B + tray a) = order A B + tray a := by simp [order, add_assoc]
  apply Trace.ext
  · rfl
  · simp only [rows_step,rows_enlarge,charge,e,h.p R g.order y]
  · funext; rw [earned_step,e,h.gain R g.order y]; rfl

lemma H (R : D.Ready) (h : Supply τ.roots a) {X} (g : τ.Good X)
    (y : tap D.y.sym ≤ X) {F : Type} {f : E.Ω → F} (l : τ.Live X f) :
    (τ.enlarge (sites a)).H (X + tray a) f = τ.H X f := by
  have z := h.p R (g.read l 1)
    ((show tap D.y.sym ≤ X.stamp 0 from Test.stamp_mono _ y).trans Test.fst_le)
  simpa [Trace.H,add_right_comm] using z

end Supply

namespace Stage

variable {S T : D.Stage}

lemma Safe.slide (g : S.Safe) (m : x ∈ S.box) (t) : S.τ.Good (S.slide x t) :=
  g.good.transfer (.blind (by rw [S.slide_stamp m, foot_stamp]))
    (.blind (by rw [S.slide_stamp m, foot_stamp]))

lemma Safe.plus (R : D.Ready) (g : S.Safe) (h : Supply S.τ.roots a) :
    (S.plus a).Safe where
  good := by rw [foot_shift S (g.dis h)]; exact h.good R g.good S.y_foot
  y := S.τ.left_sub _ g.y
  typed _ m := (Finset.mem_union.mp m).elim (g.typed _) (fun j => (h.fresh _ j).typed R)
  sites := by rw [box_plus, sites_union, τ_plus, roots_enlarge]; exact Finset.union_subset_union g.sites le_rfl

lemma Safe.opens (R : D.Ready) (g : S.Safe) (o : S.Opens T) : T.Safe := by
  obtain ⟨_,h,rfl⟩ := o; exact g.plus R h

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Cargo -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {a : D.Box} {x : D.Ticket}

lemma Ticket.Fresh.ht (R : D.Ready) (h : x.Fresh) : x.loc.ht ≤ toll x.slot := by
  obtain ⟨s,z,rfl⟩ := h
  change z.root.ht ≤ _
  rw [z.ht, slot_ticket, toll_supply]
  exact R.cost s

lemma Ticket.Fresh.leak (R : D.Ready) (h : x.Fresh) (τ : E.Trace) :
    τ.May (tap x.sig) (tap D.y.sym (-1) + tap x.loc.sym) D.leak := by
  obtain ⟨s,z,rfl⟩ := h
  change τ.May (tap (D.buy s z).sig) _ _
  rw [buy_same]
  exact (R.issue_leak s z τ).up (Test.add_le.mpr
    ⟨(z.from_root _).trans Test.snd_le,Test.fst_le⟩)

lemma Supply.leak (R : D.Ready) {r} (h : Supply r a) (τ : E.Trace) :
    τ.May (tray a) (tap D.y.sym (-1) + rootsTest (sites a) 0) (a.card * D.leak) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact .sum (fun _ m => ((h.fresh _ m).leak R τ).up
    (add_le_add le_rfl (root_in (site m) _)))

namespace Stage

variable {S T : D.Stage}

def stress (S : D.Stage) : Exact E.Ω := tap D.y.sym (-1) + tray S.box

lemma Safe.stress (g : S.Safe) : S.τ.Good S.stress :=
  g.good.transfer (.blind (by simp [Stage.stress,foot])) (.blind (by simp [Stage.stress,foot]))

lemma Safe.stress_plus (R : D.Ready) (g : S.Safe) (h : Supply S.τ.roots a) :
    (S.plus a).τ.p (S.plus a).stress ≤ S.τ.p S.stress + a.card * D.leak := by
  have j := good_roots (Expedition.sites a) 0
  have b := (g.stress.enlarge j h.dis).bid
  have eq := g.stress.spectate j h.dis
  rw [rootsTest_stamp] at eq
  rw [eq] at b
  have c := b.use (h.leak R _) (add_le_add Test.fst_le le_rfl)
  refine (c.down ?_).cold (g.plus R h).stress
  rw [Stage.stress, box_plus, tray_union (g.dis h), ← add_assoc]
  exact add_le_add Test.fst_le le_rfl

lemma spent_plus (R : D.Ready) (h : Supply S.τ.roots a) :
    D.spent (S.plus a).τ ≤ D.spent S.τ + ∑ x ∈ a, toll x.slot := by
  unfold spent
  rw [τ_plus, roots_enlarge, Finset.sum_union h.dis]
  simp only [earned_enlarge]
  rw [add_sub_right_comm]
  unfold sites
  rw [Finset.sum_image h.inj]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ m => (h.fresh _ m).ht R)

lemma Safe.slide_opens (R : D.Ready) (g : S.Safe) (o : S.Opens T) (m : x ∈ S.box) (t) :
    T.τ.p (T.slide x t) = S.τ.p (S.slide x t) := by
  obtain ⟨a,h,rfl⟩ := o
  unfold Stage.slide
  have d := g.dis h
  rw [base_shift S d (d.mono_left (Finset.singleton_subset_iff.mpr m)), add_right_comm]
  exact h.p R (g.slide m _) ((S.y_base _).trans Test.fst_le)

lemma Linear.opens (R : D.Ready) (g : S.Safe) (o : S.Opens T)
    (m : x ∈ S.box) (l : S.Linear x) : T.Linear x := by
  intro t ht
  rw [g.slide_opens R o m]
  exact l t ht

lemma Safe.linear_plus_single (R : D.Ready) (g : S.Safe)
    (h : Supply S.τ.roots {x}) : (S.plus {x}).Linear x := by
  obtain ⟨s,z,rfl⟩ := h.fresh x (by simp)
  let y := (D.buy s z).ticket
  have u : z.root ∉ S.τ.roots := by
    simpa [Ticket.loc, Tag.ticket, buy] using h.dis
  intro t ht
  have b := (z.add_good g.good u t).bid
  have zero : S.τ.p S.foot = 0 := by simpa using g.good.zero
  rw [z.add_p g.good u t,zero,zero_add,R.rate] at b
  have c := b.use (R.issue_price s z t _)
    (Test.add_le.mpr ⟨Test.snd_le,S.y_foot.trans Test.fst_le⟩)
  have m : y ∈ (S.plus {y}).box := by simp [box_plus]
  have v := (g.plus R h).slide m t
  rw [τ_plus, sites_singleton] at v ⊢
  refine ((c.down ?_).cold v).trans ?_
  · have e : (S.plus {y}).base {y} = S.foot := by
      simpa using S.base_put (a := ∅) (g.dis h)
    rw [Stage.slide,e]
    exact add_le_add Test.fst_le (buy_same s z t).le
  · rw [slot_ticket,wrate_supply,werr_supply]
    have d : 0 ≤ P.s.dust := by unfold Scale.dust Scale.H; positivity
    exact add_le_add le_rfl (mul_le_of_le_one_left d ht)

lemma Safe.linear_fresh (R : D.Ready) (g : S.Safe)
    (h : Supply S.τ.roots a) (m : x ∈ a) : (S.plus a).Linear x :=
  have sub := Finset.singleton_subset_iff.mpr m
  (g.linear_plus_single R (h.sub sub)).opens R (g.plus R (h.sub sub))
    (S.opens_sub h sub) (by simp [box_plus])

def burner (S : D.Stage) (f : E.Seat D.machine.fuel) : Exact E.Ω := S.foot + tap f.sym

variable {f : E.Seat D.machine.fuel}

lemma Safe.burn (g : S.Safe) (m : f.root ∉ S.τ.roots) : (S.Fueled f).Good (S.burner f) :=
  f.add_good g.good m _

lemma burner_stamp (S : D.Stage) (f) : (S.burner f).stamp 0 = S.burner f := by simp [burner]

lemma Safe.burn_opens (R : D.Ready) (g : S.Safe) (o : S.Opens T) (m : f.root ∉ T.τ.roots)
    {F : Type} {p : E.Ω → F} (l : (S.Fueled f).Live (S.burner f) p) :
    (T.Fueled f).H (T.burner f) p = (S.Fueled f).H (S.burner f) p := by
  obtain ⟨a,h,rfl⟩ := o
  rw [τ_plus, mem_roots_enlarge, not_or] at m
  have j : Supply (S.Fueled f).roots a := h.at_roots (by simp [Fueled,roots_enlarge,h.dis,m.2])
  unfold Fueled burner
  rw [τ_plus,enlarge_comm,S.foot_shift (g.dis h), add_right_comm]
  exact j.H R (g.burn m.1) (S.y_foot.trans Test.fst_le) l

lemma burn_live {α : Shape P.g} {x y : E.Ω → α.Label} (R : D.Ready)
    (ty : D.machine.Typed α y) (lx : S.τ.Live S.foot x) (ly : S.τ.Live S.foot y) :
    (S.Fueled f).Live (S.burner f) (x - D.machine.T f α y) :=
  Live.map₂ (Live.enlarge_left lx _ _)
    ((R.works.known f α y ty _).trans (.add (Live.enlarge_left ly _ _) (.le Test.snd_le)))
    (· - ·)

lemma Safe.type {t : P.Port} {y : D.Tag (.key t)} (g : S.Safe) (m : y.ticket ∈ S.box) :
    D.machine.Typed t.shape y.sig := g.typed _ m

variable {t : P.Port} {u v : D.Tag (.key t)}

lemma Safe.burn_ticket (R : D.Ready) (g : S.Safe)
    (mu : u.ticket ∈ S.box) (mv : v.ticket ∈ S.box) :
    (S.Fueled f).Live (S.burner f) (@Sub.sub (E.Ω → t.shape.Label) _ u.sig (D.machine.T f t.shape v.sig)) :=
  burn_live R (g.type mv) (.le (S.in_foot mu)) (.le (S.in_foot mv))

lemma Absorbs.opens (R : D.Ready) (g : S.Safe) (o : S.Opens T)
    (mu : u.ticket ∈ S.box) (mv : v.ticket ∈ S.box) (h : S.Absorbs u v) :
    T.Absorbs u v :=
  fun _ m => (g.burn_opens R o m (g.burn_ticket R mu mv)).le.trans
    (h _ (fun e => m (o.roots e)))

private lemma absorb_at (R : D.Ready) (k : P.C.Key) (x z : E.Seat (D.raw (.key k))) (f)
    (n : [D.y,x.root,z.root,f.root].Nodup)
    (s := ({D.y,x.root,z.root,f.root} : Finset E.Root)) (hs : s = {D.y,x.root,z.root,f.root} := by rfl)
    (p := @Sub.sub (E.Ω → (P.C.shape k).Label) _ (D.issue (.key k) x) (D.machine.T f (P.C.shape k) (D.issue (.key k) z)))
    (hp : p = @Sub.sub (E.Ω → (P.C.shape k).Label) _ (D.issue (.key k) x) (D.machine.T f (P.C.shape k) (D.issue (.key k) z)) := by rfl) :
    (start s).Live (rootsTest s 0) p ∧
    (start s).H (rootsTest s 0) p ≤ P.rate (.key k) + P.s.dust := by
  let A := tap D.y.sym + tap x.sym + tap z.sym + tap f.sym
  have l : (start s).Live A p := by
    rw [hp]
    refine Live.map₂ ?_ ?_ (fun a b : (P.C.shape k).Label => a - b)
    · exact (R.issue_live _ _ _).up
        ((Test.add_le.mpr ⟨Test.snd_le, Test.fst_le⟩).trans (Test.fst_le.trans Test.fst_le))
    · refine (R.works.known f _ _ (R.issue_typed k z) _).trans (.add ?_ (.le Test.snd_le))
      exact (R.issue_live _ _ _).up
        ((Test.add_le.mpr ⟨Test.snd_le, Test.fst_le.trans Test.fst_le⟩).trans Test.fst_le)
  have d := R.absorb k x z f n
  rw [← hp,← hs] at d
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n

  have e : rootsTest s 0 =
      tap D.y.sym + tap x.root.sym + tap z.root.sym + tap f.root.sym := by
    rw [hs, rootsTest_insert, rootsTest_insert, rootsTest_insert, rootsTest_singleton]
    · abel
    all_goals simp; tauto
  have a : A ≤ rootsTest s 0 := by
    rw [e]
    exact add_le_add (add_le_add (add_le_add le_rfl (x.from_root _)) (z.from_root _)) (f.from_root _)
  have b : rootsTest s 0 ≤ A := by
    rw [e]
    exact add_le_add (add_le_add (add_le_add le_rfl (x.to_root _)) (z.to_root _)) (f.to_root _)
  have g := good_roots s 0
  exact ⟨l.up a,((g.transfer (.le a) (.le b)).H_frame g (l.up a) (.le b)).trans d⟩

lemma Safe.absorb_fresh (R : D.Ready) (g : S.Safe) (h : Supply S.τ.roots a)
    (mu : u.ticket ∈ a) (mv : v.ticket ∈ a) (ne : u.ticket ≠ v.ticket) :
    (S.plus a).Absorbs u v := by
  have nat : t.Native := not_not.mp (h.fresh _ mu).free
  obtain ⟨k,rfl⟩ := nat
  obtain ⟨x,rfl⟩ := (h.fresh _ mu).origin (s₀ := .key k)
  obtain ⟨z,rfl⟩ := (h.fresh _ mv).origin (s₀ := .key k)
  intro f old
  have m := old
  have mx : x.root ∈ Expedition.sites a := site mu
  have mz : z.root ∈ Expedition.sites a := site mv
  rw [τ_plus, mem_roots_enlarge, not_or] at m

  have yy := g.y
  have nx := Finset.disjoint_right.mp h.dis mx
  have nz := Finset.disjoint_right.mp h.dis mz
  have sep : x.root ≠ z.root := fun e => ne (h.inj mu mv e)
  have n : [D.y,x.root,z.root,f.root].Nodup := by simp; grind
  obtain ⟨l,d⟩ := absorb_at R k x z f n
  have sub : ({D.y,x.root,z.root,f.root} : Finset E.Root) ⊆ ((S.plus a).Fueled f).roots := by
    simp [Finset.insert_subset_iff,Fueled,τ_plus,yy,mx,mz]
  have t := g.plus R h
  exact ((t.burn old).H_origin
    (t.burn_ticket R (Finset.mem_union_right _ mu) (Finset.mem_union_right _ mv))
    sub l).trans d

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Symmetry -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma buy_perm (R : D.Ready) (π : E.Perm) (h : π.root D.y = D.y) (s)
    (x z : E.Seat (D.raw s)) (e : π.root x.root = z.root) :
    (D.buy s x).sig ∘ π.act = (D.buy s z).sig := by
  rw [← x.perm_of_root π z e]
  cases s <;> exact (R.issue_perm π h _ x).symm

lemma Ticket.Fresh.fixed {q : D.Ticket} (R : D.Ready) (f : q.Fresh)
    (π : E.Perm) (h : π.root D.y = D.y) (e : π.root q.loc = q.loc) :
    q.sig ∘ π.act = q.sig := by
  obtain ⟨s,x,rfl⟩ := f; exact buy_perm R π h s x x e

namespace Stage

variable {S T : D.Stage} {π ρ : E.Perm} {s : P.W.Slot} {x y : D.Tag s}

lemma Safe.on (g : S.Safe) {z : D.Ticket} (m : z ∈ S.box) : On S.τ.roots z.sig :=
  Live.on (.le (S.in_foot m)) g.good.based

structure Motion (S : D.Stage) (π : E.Perm) : Prop where
  y : π.root D.y = D.y
  τ : S.τ.perm π = S.τ

structure Switch (S : D.Stage) (x z₂ : D.Tag s) (π : E.Perm) : Prop extends S.Motion π where
  fst : x.sig ∘ π.act = z₂.sig
  snd : z₂.sig ∘ π.act = x.sig
  fixed : ∀ z ∈ S.box, z ≠ x.ticket → z ≠ z₂.ticket → z.sig ∘ π.act = z.sig

lemma Symmetric.get (h : S.Symmetric) (a : x.ticket ∈ S.box) (b : y.ticket ∈ S.box) :
    ∃ π, S.Switch x y π := by
  obtain ⟨π,f,t,i,j,k⟩ := h s x y a b
  exact ⟨π,⟨f,t⟩,i,j,k⟩

lemma symmetric_of (h : ∀ (s) (x y : D.Tag s), x.ticket ∈ S.box → y.ticket ∈ S.box →
    ∃ π, S.Switch x y π) : S.Symmetric := by
  intro s x y a b
  obtain ⟨π,m⟩ := h s x y a b
  exact ⟨π,m.y,m.τ,m.fst,m.snd,m.fixed⟩

lemma Motion.sym (h : S.Motion π) : D.y.sym ∘ π.act = D.y.sym :=
  (On.root (Set.mem_singleton D.y)).fixed (by simpa using h.y)

lemma Motion.roots (h : S.Motion π) : π.push S.τ.roots = S.τ.roots :=
  congrArg Trace.roots h.τ

lemma Motion.in_roots (h : S.Motion π) {r} (m : r ∈ S.τ.roots) : π.root r ∈ S.τ.roots :=
  h.roots ▸ π.mem_push.mpr m

lemma Motion.one : S.Motion 1 := ⟨rfl,S.τ.perm_one⟩

lemma Motion.mul (h : S.Motion π) (j : S.Motion ρ) : S.Motion (π * ρ) :=
  ⟨by rw [Perm.root_mul,j.y,h.y], by rw [perm_mul,j.τ,h.τ]⟩

lemma Safe.motion_congr (g : S.Safe) (h : S.Motion π) (e : Set.EqOn ρ.root π.root S.τ.roots) :
    S.Motion ρ :=
  ⟨(e g.y).trans h.y,(g.good.supported.congr _ _ e).trans h.τ⟩

lemma Motion.restrict (h : S.Motion π) {r : Finset E.Root} (d : Disjoint S.τ.roots r) :
    ∃ ρ : E.Perm, Set.EqOn ρ.root π.root S.τ.roots ∧ Set.EqOn ρ.root id r := by
  obtain ⟨ρ,p,q⟩ := Perm.exists_map_avoiding r (Subtype.val (p := (· ∈ S.τ.roots)))
    (π.root ∘ Subtype.val) Subtype.val_injective (π.root.injective.comp Subtype.val_injective)
    (fun i => Finset.disjoint_left.mp d i.2)
    (fun i => Finset.disjoint_left.mp d (h.in_roots i.2)) (fun _ => rfl)
  exact ⟨ρ,fun _ m => p ⟨_,m⟩,q⟩

lemma Switch.refl : S.Switch x x 1 :=
  ⟨.one, by simp, by simp, fun _ _ _ _ => by simp⟩

lemma Safe.switch_congr (g : S.Safe) (a : x.ticket ∈ S.box) (b : y.ticket ∈ S.box)
    (h : S.Switch x y π) (e : Set.EqOn ρ.root π.root S.τ.roots) :
    S.Switch x y ρ :=
  ⟨g.motion_congr h.toMotion e,
   ((g.on a).congr e).trans h.fst,((g.on b).congr e).trans h.snd,
   fun _ m i j => ((g.on m).congr e).trans (h.fixed _ m i j)⟩

lemma Symmetric.avoiding (h : S.Symmetric) (g : S.Safe) (a : x.ticket ∈ S.box)
    (b : y.ticket ∈ S.box) {r : Finset E.Root} (d : Disjoint S.τ.roots r) :
    ∃ π : E.Perm, S.Switch x y π ∧ Set.EqOn π.root id r := by
  obtain ⟨π,p⟩ := h.get a b
  obtain ⟨ρ,i,j⟩ := p.toMotion.restrict d
  exact ⟨ρ,g.switch_congr a b p i,j⟩

variable {c : D.Box}

lemma Motion.plus (h : S.Motion π) (e : π.push (sites c) = sites c) :
    (S.plus c).Motion π :=
  ⟨h.y,by rw [τ_plus,perm_enlarge,h.τ,e]⟩

lemma Switch.plus (R : D.Ready) (h : S.Switch x y π)
    (k : Supply S.τ.roots c) (e : Set.EqOn π.root id (sites c)) :
    (S.plus c).Switch x y π :=
  ⟨h.toMotion.plus (π.push_fixed e),h.fst,h.snd,fun _ m i j =>
    (Finset.mem_union.mp m).elim (fun l => h.fixed _ l i j)
      (fun r => (k.fresh _ r).fixed R π h.y (e (site r)))⟩

lemma Safe.switch_fresh (R : D.Ready) (g : S.Safe) (k : Supply S.τ.roots c)
    (a : x.ticket ∈ c) (b : y.ticket ∈ c) : ∃ π, (S.plus c).Switch x y π := by
  obtain ⟨u,e⟩ := not_owned_iff.mp (show ¬ owned s from (k.fresh _ a).free)
  subst s
  obtain ⟨v,rfl⟩ := (k.fresh _ a).origin
  obtain ⟨w,rfl⟩ := (k.fresh _ b).origin
  let p : c := ⟨_,a⟩
  let q : c := ⟨_,b⟩
  let r (i : c) := i.val.loc
  have inj : Function.Injective r := fun i j h => Subtype.ext (k.inj i.2 j.2 h)
  have m (i : c) : r i ∉ S.τ.roots := Finset.disjoint_right.mp k.dis (site i.2)
  have col (i : c) : (r i).color = (r (Equiv.swap p q i)).color := by
    by_cases e : i = p
    · rw [e,Equiv.swap_apply_left]; rfl
    by_cases f : i = q
    · rw [f,Equiv.swap_apply_right]; rfl
    rw [Equiv.swap_apply_of_ne_of_ne e f]
  obtain ⟨σ,h,j⟩ := Perm.exists_map_avoiding S.τ.roots r
    (fun i => r (Equiv.swap p q i)) inj (inj.comp (Equiv.swap p q).injective) m (fun _ => m _) col
  have t : S.Motion σ := g.motion_congr .one j

  refine ⟨σ,t.plus ?_,buy_perm R _ t.y _ _ _ ?_,buy_perm R _ t.y _ _ _ ?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro z₁ hz₁
      obtain ⟨z₂,hz₂,rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hz₂
      change σ.root (r ⟨z,hz⟩) ∈ _
      rw [h]
      exact site (Equiv.swap p q ⟨z,hz⟩).property
    · simp [Perm.push]
  · have e := h p; rw [Equiv.swap_apply_left] at e; exact e
  · have e := h q; rw [Equiv.swap_apply_right] at e; exact e
  · intro z mz np nq
    rcases Finset.mem_union.mp mz with l|l
    · exact (g.on l).fixed j
    apply (k.fresh _ l).fixed R σ t.y
    have e := h ⟨z,l⟩
    rw [Equiv.swap_apply_of_ne_of_ne] at e
    · exact e
    · exact fun s => np (congrArg Subtype.val s)
    · exact fun s => nq (congrArg Subtype.val s)

lemma pairs_split {a b : D.Box} (sep : ∀ p ∈ a, ∀ q ∈ b, p.slot ≠ q.slot)
    (mx : x.ticket ∈ a ∪ b) (my : y.ticket ∈ a ∪ b) :
    (x.ticket ∈ a ∧ y.ticket ∈ a) ∨ (x.ticket ∈ b ∧ y.ticket ∈ b) := by
  rcases Finset.mem_union.mp mx with u|u <;> rcases Finset.mem_union.mp my with v|v
  · exact .inl ⟨u,v⟩
  · exact (sep _ u _ v rfl).elim
  · exact (sep _ v _ u rfl).elim
  · exact .inr ⟨u,v⟩

lemma State.opens (R : D.Ready) (g : S.State) (o : S.Opens T) : T.Sound := by
  obtain ⟨c,h,rfl⟩ := o
  have sep : ∀ p ∈ S.box, ∀ q ∈ c, p.slot ≠ q.slot :=
    fun _ a _ b e => (h.fresh _ b).free (e ▸ g.stored _ a)
  refine { g.toSafe.plus R h with
    symm := ?_, linear := ?_, absorb := ?_
    ink := add_nonneg g.ink (Nat.cast_nonneg _)
    earned := g.earned, leak := ?_ }
  · apply symmetric_of
    intro _ _ _ a b
    rcases pairs_split sep a b with ⟨u,v⟩|⟨u,v⟩
    · obtain ⟨σ,i,j⟩ := g.symm.avoiding g.toSafe u v h.dis
      exact ⟨_,i.plus R h j⟩
    · exact g.toSafe.switch_fresh R h u v

  · intro _ m
    rcases Finset.mem_union.mp m with a|a
    · exact (g.linear _ a).opens R g.toSafe (S.opens h) a
    · exact g.toSafe.linear_fresh R h a
  · intro _ f _ _ a b ne
    rcases pairs_split sep a b with ⟨u,v⟩|⟨u,v⟩
    · exact (g.absorb f u v ne).opens R g.toSafe (S.opens h) u v
    · exact g.toSafe.absorb_fresh R h u v ne
  · refine (g.toSafe.stress_plus R h).trans ?_
    change _ ≤ _ + (S.ink + c.card) * _
    rw [add_mul, ← add_assoc]
    exact add_le_add g.leak le_rfl

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Draw -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

open Function

structure Draw (D : Expedition E P) (l : P.Lot) where
  atSlot (i : l.I) : D.Tag (l.slot i)
  inj : Injective fun i => (atSlot i).ticket

namespace Draw

variable {l m : P.Lot} {S T : D.Stage} {a : D.Box}

abbrev atTicket (x : D.Draw l) (i) := (x.atSlot i).ticket
abbrev sig (x : D.Draw l) (i) := (x.atSlot i).sig

def box (x : D.Draw l) : D.Box :=
  Finset.univ.image x.atTicket

lemma ext {x y : D.Draw l} (e : ∀ i, x.atSlot i = y.atSlot i) : x = y := by
  cases x; cases y; congr; exact funext e

variable (x : D.Draw l)

lemma mem (i) : x.atTicket i ∈ x.box := Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma mem_iff {p} : p ∈ x.box ↔ ∃ i, x.atTicket i = p := by simp [box]

lemma sub_iff : x.box ⊆ a ↔ ∀ i, x.atTicket i ∈ a := by
  refine ⟨fun h i => h (x.mem i),fun h p m => ?_⟩
  obtain ⟨_,rfl⟩ := x.mem_iff.mp m; exact h _

lemma card : x.box.card = l.size := by
  rw [box,Finset.card_image_of_injective _ x.inj,Finset.card_univ]
  rfl

lemma sum_box {G : Type*} [AddCommMonoid G] (f : D.Ticket → G) :
    ∑ p ∈ x.box, f p = ∑ i, f (x.atTicket i) :=
  Finset.sum_image x.inj.injOn

lemma tray_box (d) : tray x.box d = ∑ i, tap (x.sig i) d := x.sum_box _

def pick (f : m.I → l.I) (i : Injective f) (e : ∀ j, l.slot (f j) = m.slot j) :
    D.Draw m where
  atSlot j := e j ▸ x.atSlot (f j)
  inj := fun j k h => i (x.inj ((Tag.cast_ticket (e j) _).symm.trans (h.trans (Tag.cast_ticket (e k) _))))

lemma pick_at (f : m.I → l.I) (i e j) :
    (x.pick f i e).atTicket j = x.atTicket (f j) := Tag.cast_ticket ..

lemma pick_sub (f : m.I → l.I) (i e) : (x.pick f i e).box ⊆ x.box :=
  (sub_iff _).mpr fun _ => by rw [pick_at]; exact x.mem _

lemma pick_box (f : m.I → l.I) (s : Surjective f) (i e) : (x.pick f i e).box = x.box :=
  Finset.Subset.antisymm (x.pick_sub ..) (x.sub_iff.mpr (fun j => by
    obtain ⟨_,rfl⟩ := s j
    exact (mem_iff _).mpr ⟨_,pick_at ..⟩))

def single {s} (p : D.Tag s) : D.Draw (.single s) := ⟨fun _ => p,fun _ _ _ => rfl⟩

@[simp] lemma single_box {s} (p : D.Tag s) : (single p).box = {p.ticket} := by
  ext; rw [mem_iff,Finset.mem_singleton]
  exact ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨(),e.symm⟩⟩

def nil (D : Expedition E P) : D.Draw (.nil _) := ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩

lemma box_empty (h : IsEmpty l.I) : x.box = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ m =>
    (x.mem_iff.mp m).elim fun i _ => h.false i

lemma dis_iff (y : D.Draw m) : Disjoint x.box y.box ↔
    ∀ i j, x.atTicket i ≠ y.atTicket j := by
  simp [Finset.disjoint_left, x.mem_iff, y.mem_iff, eq_comm]

lemma inj_pair {α β : Type} (p : α ⊕ β → D.Ticket)
    (i : Injective fun a => p (.inl a))
    (j : Injective fun b => p (.inr b))
    (d : ∀ a b, p (.inl a) ≠ p (.inr b)) : Injective p := by
  rintro (_|_) (_|_) e
  · exact congrArg _ (i e)
  · exact (d _ _ e).elim
  · exact (d _ _ e.symm).elim
  · exact congrArg _ (j e)

def pair (y : D.Draw m) (d : Disjoint x.box y.box) : D.Draw (l.prod m) where
  atSlot := Sum.rec x.atSlot y.atSlot
  inj := inj_pair _ x.inj y.inj ((x.dis_iff _).mp d)

@[simp] lemma pair_box (y : D.Draw m) (d) : (x.pair y d).box = x.box ∪ y.box := by
  ext; rw [mem_iff, Finset.mem_union, mem_iff, mem_iff]
  exact Sum.exists

lemma unpair (p : D.Draw (l.prod m)) : ∃ x y d, p = pair x y d := by
  let x : D.Draw l := p.pick .inl Sum.inl_injective (fun _ => rfl)
  let y : D.Draw m := p.pick .inr Sum.inr_injective (fun _ => rfl)
  refine ⟨x,y,(x.dis_iff _).mpr ?_,?_⟩
  · intro i j e; cases p.inj (a₁ := .inl i) (a₂ := .inr j) e
  · apply ext; rintro (_|_) <;> rfl

variable {I : Type} [Fintype I] {ll : I → P.Lot} (z : D.Draw (.pi ll))

def nth (i) : D.Draw (ll i) :=
  z.pick (fun j => ⟨i,j⟩) (by intro _ _ e; exact eq_of_heq (Sigma.mk.inj e).2) (fun _ => rfl)

lemma nth_sub (i) : (z.nth i).box ⊆ z.box := z.pick_sub ..

lemma nth_dis {i j} (n : i ≠ j) : Disjoint (z.nth i).box (z.nth j).box :=
  (dis_iff _ _).mpr fun p q e =>
    n (congrArg Sigma.fst (z.inj (a₁ := ⟨i,p⟩) (a₂ := ⟨j,q⟩) e))

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Orbit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

def Ticket.sound (p : D.Ticket) : (s : P.W.Slot) × (E.Ω → P.W.Sym s) := ⟨p.slot,p.sig⟩

namespace Stage

variable {S : D.Stage} {π : E.Perm} {s : P.W.Slot} {x y : D.Tag s} {l : P.Lot}

lemma Switch.sound (h : S.Switch x y π) {p : D.Ticket} (m : p ∈ S.box) :
    (Equiv.swap x.ticket y.ticket p).sound = ⟨p.slot,p.sig ∘ π.act⟩ := by
  by_cases e : p = x.ticket
  · rw [e,Equiv.swap_apply_left]; exact congrArg (Sigma.mk _) h.fst.symm
  by_cases d : p = y.ticket
  · rw [d,Equiv.swap_apply_right]; exact congrArg (Sigma.mk _) h.snd.symm
  rw [Equiv.swap_apply_of_ne_of_ne e d,h.fixed p m e d]; rfl

lemma box_swap {a : D.Box} (i : x.ticket ∈ a) (j : y.ticket ∈ a) {p} (m : p ∈ a) :
    Equiv.swap x.ticket y.ticket p ∈ a := by
  by_cases e : p = x.ticket
  · rw [e,Equiv.swap_apply_left]; exact j
  by_cases d : p = y.ticket
  · rw [d,Equiv.swap_apply_right]; exact i
  rw [Equiv.swap_apply_of_ne_of_ne e d]; exact m

lemma Switch.tray_eq (h : S.Switch x y π) {a : D.Box} (m : a ⊆ S.box)
    (i : x.ticket ∈ a) (j : y.ticket ∈ a) (d) :
    (tray a d).pull π.act = tray a d := by
  unfold tray
  rw [Test.sum_pull]
  refine Finset.sum_nbij' (Equiv.swap x.ticket y.ticket) (Equiv.swap x.ticket y.ticket)
    (fun _ => box_swap i j) (fun _ => box_swap i j) (by simp) (by simp) ?_
  intro p mp
  rw [Test.exact_pull]
  exact congrArg (fun z => tap z.2 d) (h.sound (m mp)).symm

lemma Switch.draw (h : S.Switch x y π) (i : x.ticket ∈ S.box) (j : y.ticket ∈ S.box)
    {z : D.Draw l} (b : z.box ⊆ S.box) :
    ∃ w : D.Draw l, w.box ⊆ S.box ∧
      (∀ k, w.atTicket k = Equiv.swap x.ticket y.ticket (z.atTicket k)) ∧
      (∀ k, z.sig k ∘ π.act = w.sig k) := by
  have e (k) := h.sound (b (z.mem k))
  choose v f using fun k => Ticket.by_slot _ (s := l.slot k) (congrArg Sigma.fst (e k))
  let w : D.Draw l := ⟨v,fun k l g => z.inj
    ((Equiv.swap ..).injective ((f k).trans (g.trans (f l).symm)))⟩
  refine ⟨w,w.sub_iff.mpr ?_,fun k => (f k).symm,?_⟩
  · intro k
    show (v k).ticket ∈ _
    rw [← f]; exact box_swap i j (b (z.mem k))
  · intro k
    exact (sigma_mk_injective
      (((congrArg Ticket.sound (f k)).symm).trans (e k))).symm

structure Sends (S : D.Stage) (z w : D.Draw l) (π : E.Perm) : Prop extends S.Motion π where
  foot : S.foot.pull π.act = S.foot
  sig : ∀ i, z.sig i ∘ π.act = w.sig i
  fixed : ∀ p ∈ S.box, p ∉ z.box → p ∉ w.box → p.sig ∘ π.act = p.sig

private lemma partial_draw (h : S.Symmetric) (u : Finset l.I)
    {z w : D.Draw l} (a : z.box ⊆ S.box) (b : w.box ⊆ S.box)
    (matchEq : ∀ k, k ∉ u → z.atTicket k = w.atTicket k) :
    ∃ π, S.Sends z w π := by
  induction u using Finset.induction_on generalizing z with
  | empty =>
    obtain rfl : z = w := Draw.ext fun _ => Tag.ticket_injective (matchEq _ (by simp))
    exact ⟨1,.one, by simp, by simp, by simp⟩
  | @insert k u _ ih =>
    have i := a (z.mem k)
    have j := b (w.mem k)
    obtain ⟨π,g⟩ := h.get i j
    obtain ⟨v,c,d,e⟩ := g.draw i j a
    obtain ⟨ρ,t⟩ := ih c (by
      intro r m
      rw [d]
      by_cases n : r = k
      · rw [n]; exact Equiv.swap_apply_left ..
      have f := matchEq r (by simp [n,m])
      rw [Equiv.swap_apply_of_ne_of_ne (fun p => n (z.inj p))
        (fun p => n (w.inj (f.symm.trans p)))]
      exact f)

    refine ⟨ρ * π,t.toMotion.mul g.toMotion,?_,?_,?_⟩
    · have f : S.foot.pull π.act = S.foot := by
        rw [Stage.foot,Test.add_pull,Test.exact_pull,g.toMotion.sym,g.tray_eq le_rfl i j]
      rw [Perm.act_mul, ← Test.pull_pull, f,t.foot]
    · intro r; rw [Perm.act_mul, ← Function.comp_assoc,e,t.sig]
    · intro p m nz nw
      have np : p ≠ z.atTicket k := fun f => nz (f.symm ▸ z.mem k)
      have nq : p ≠ w.atTicket k := fun f => nw (f.symm ▸ w.mem k)
      have nv : p ∉ v.box := by
        intro mv
        obtain ⟨r,eq⟩ := v.mem_iff.mp mv
        rw [d, ← Equiv.swap_apply_of_ne_of_ne np nq] at eq
        exact nz ((Equiv.swap ..).injective eq ▸ z.mem r)
      rw [Perm.act_mul, ← Function.comp_assoc,g.fixed p m np nq,t.fixed p m nv nw]

variable {z w : D.Draw l}

lemma Symmetric.draw (h : S.Symmetric) (a : z.box ⊆ S.box) (b : w.box ⊆ S.box) :
    ∃ π, S.Sends z w π :=
  partial_draw h .univ a b (by simp)

lemma Sends.base (t : S.Sends z w π) (a : z.box ⊆ S.box) (b : w.box ⊆ S.box) :
    (S.base z.box).pull π.act = S.base w.box := by
  have e : (tray z.box).pull π.act = tray w.box := by simp [Draw.tray_box,t.sig]
  have : IsRightCancelAdd (Exact E.Ω) := inferInstanceAs (IsRightCancelAdd (Multiset _))
  apply add_right_cancel (b := tray w.box)
  rw [S.restore b, ← e, ← Test.add_pull,S.restore a,t.foot]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Stock -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {a b : D.Box} {r : Finset E.Root} {l m : P.Lot} {S T : D.Stage}

def stock (a : D.Box) (s : P.W.Slot) := (a.filter (fun x => x.slot = s)).card

lemma stock_sum (a : D.Box) (s) :
    stock a s = ∑ x ∈ a, if x.slot = s then 1 else 0 := by simp [stock]

lemma stock_mono (h : a ⊆ b) (s) : stock a s ≤ stock b s :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma stock_union (d : Disjoint a b) (s) :
    stock (a ∪ b) s = stock a s + stock b s := by
  rw [stock_sum,stock_sum,stock_sum,Finset.sum_union d]

lemma stock_sdiff (h : b ⊆ a) (s) :
    stock (a \ b) s + stock b s = stock a s := by
  rw [← stock_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset h]

lemma stock_zero {s} : stock a s = 0 ↔ ∀ x ∈ a, x.slot ≠ s := by simp [stock]

def wanted (l : P.Lot) (s : P.W.Slot) := ∑ i, if l.slot i = s then 1 else (0 : ℕ)

lemma wanted_key (l : P.Lot) (t) : wanted l (.key t) = needs l t := rfl

lemma wanted_count (l : P.Lot) (s) :
    wanted l s = Fintype.card {i // l.slot i = s} := by simp [wanted, Fintype.card_subtype]

lemma wanted_zero {s} (h : ∀ i, l.slot i ≠ s) : wanted l s = 0 := by simp [wanted,h]

lemma Draw.stock_box (x : D.Draw l) (s) : stock x.box s = wanted l s := by
  rw [stock_sum,x.sum_box]; rfl

lemma inject_draw (h : ∀ s, wanted l s ≤ stock a s) :
    ∃ x : D.Draw l, x.box ⊆ a := by
  let lot (s) := a.filter (fun x => x.slot = s)
  have g (s) : Fintype.card {i // l.slot i = s} ≤ Fintype.card (lot s) := by
    rw [← wanted_count,Fintype.card_coe]; exact h s
  let f (s) := Classical.choice (Function.Embedding.nonempty_of_card_le (g s))
  let p (s : P.W.Slot) (i : l.I) (e : l.slot i = s) := (f s ⟨i,e⟩).val
  let z (i) := p _ i rfl
  have zg (i) : z i ∈ a ∧ (z i).slot = l.slot i :=
    Finset.mem_filter.mp (f _ ⟨i,rfl⟩).property
  have za (i s) (e : l.slot i = s) : z i = p s i e := by cases e; rfl
  choose q qe using fun i => (z i).by_slot (zg i).2
  have qi : Function.Injective fun i => (q i).ticket := by
    intro i j e
    have d : z i = z j := (qe i).trans (e.trans (qe j).symm)
    have eq : l.slot i = l.slot j := congrArg Ticket.slot e
    rw [za i _ eq] at d
    exact congrArg Subtype.val ((f _).injective (Subtype.ext d))
  let x : D.Draw l := ⟨q,qi⟩
  exact ⟨x,x.sub_iff.mpr (fun i => show (q i).ticket ∈ a from qe i ▸ (zg i).1)⟩

lemma supply_one_many (D : Expedition E P) (r : Finset E.Root) {s : P.W.Slot}
    (f : ¬ owned s) (n : ℕ) : ∃ a : D.Box, Supply r a ∧ stock a s = n := by
  obtain ⟨u,rfl⟩ := not_owned_iff.mp f
  induction n with
  | zero => exact ⟨∅,.empty,by simp [stock]⟩
  | succ n ih =>
    obtain ⟨a,h,q⟩ := ih
    obtain ⟨x,m⟩ := Seat.exists_fresh (D.raw u) (r ∪ sites a)
    rw [Finset.mem_union,not_or] at m
    let z := (D.buy u x).ticket
    have d : Disjoint (sites a) (sites {z}) := by
      rw [sites_singleton, Finset.disjoint_singleton_right]; exact m.2
    exact ⟨_,h.union (.single ⟨u,x,rfl⟩ m.1) d,by
      rw [stock_union (box_dis d),q,stock_sum]
      rw [Finset.sum_singleton, ite_eq_left (by rfl)]⟩

lemma supply_many (D : Expedition E P) (r : Finset E.Root) (z : P.W.Slot → ℕ)
    (t : Finset P.W.Slot) :
    ∃ a : D.Box, Supply r a ∧ ∀ s ∈ t, ¬ owned s → z s ≤ stock a s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,.empty,by simp⟩
  | @insert s _ _ ih =>
    obtain ⟨a,h,g⟩ := ih
    by_cases f : owned s
    · refine ⟨a,h,?_⟩; simpa [f] using g

    obtain ⟨b,k,q⟩ := D.supply_one_many (r ∪ sites a) f (z s)
    refine ⟨_,h.union (k.mono Finset.subset_union_left) (k.dis.mono_left Finset.subset_union_right),?_⟩
    intro i m u
    rcases Finset.mem_insert.mp m with rfl|v
    · exact q.ge.trans (stock_mono Finset.subset_union_right _)
    · exact (g i v u).trans (stock_mono Finset.subset_union_left _)

/-- Enough owned stock for a lot. -/
def Enough (a : D.Box) (l : P.Lot) :=
  ∀ t : P.Port, ¬ t.Native → needs l t ≤ stock a (.key t)

lemma enough_iff : Enough a l ↔ ∀ s, owned s → wanted l s ≤ stock a s := by
  refine ⟨?_,fun h t => h (.key t)⟩
  rintro h (t|_) o
  · exact h t o
  · cases o

lemma Draw.enough (x : D.Draw l) (h : x.box ⊆ a) : Enough a l :=
  fun t _ => (x.stock_box (.key t)).ge.trans (stock_mono h _)

lemma Enough.draw (g : Enough a l) (r : Finset E.Root) :
    ∃ (b : D.Box) (x : D.Draw l), Supply r b ∧ x.box ⊆ a ∪ b := by
  obtain ⟨b,h,q⟩ := D.supply_many r (wanted l) (Finset.univ.image l.slot)
  have st (s) : wanted l s ≤ stock (a ∪ b) s := by
    by_cases f : owned s
    · exact (enough_iff.mp g _ f).trans (stock_mono Finset.subset_union_left _)

    by_cases m : s ∈ Finset.univ.image l.slot
    · exact (q _ m f).trans (stock_mono Finset.subset_union_right _)
    · rw [wanted_zero (by simpa using m)]; exact Nat.zero_le _
  obtain ⟨x,w⟩ := inject_draw st
  exact ⟨b,x,h,w⟩

lemma Enough.after (g : Enough a (l.prod m)) (x : D.Draw l) (sub : x.box ⊆ a) :
    Enough (a \ x.box) m := by
  intro t nt
  have h := g t nt
  rw [needs_prod, ← stock_sdiff sub, x.stock_box, wanted_key] at h
  omega

lemma Supply.stock {s : P.W.Slot} (h : Supply r a) (o : owned s) : stock a s = 0 :=
  stock_zero.mpr fun _ m e => (h.fresh _ m).free (e.symm ▸ o)

namespace Stage

lemma Opens.shelf (o : S.Opens T) {t : P.Port} (nt : ¬ t.Native) :
    T.shelf t = S.shelf t := by
  obtain ⟨b,h,rfl⟩ := o
  change stock (S.box ∪ b) _ = stock S.box _
  rw [← Finset.union_sdiff_self_eq_union,stock_union Finset.disjoint_sdiff,
    (h.sub Finset.sdiff_subset).stock (s := .key t) nt,add_zero]

lemma Opens.enough (o : S.Opens T) : Enough T.box l ↔ Enough S.box l :=
  ⟨fun g t n => (g t n).trans (o.shelf n).le,
   fun g t n => (g t n).trans (o.shelf n).ge⟩

lemma availability :
    (∃ (T : D.Stage) (x : D.Draw l), S.Opens T ∧ x.box ⊆ T.box) ↔ Enough S.box l := by
  constructor
  · rintro ⟨_,x,o,h⟩; exact o.enough.mp (x.enough h)
  · intro g
    obtain ⟨a,x,h,m⟩ := g.draw S.τ.roots
    exact ⟨_,x,S.opens h,m⟩

lemma Opens.bridge {U : D.Stage} (o : S.Opens T) (p : S.Opens U) (g : Enough S.box l) :
    ∃ (V : D.Stage) (x : D.Draw l), S.Opens V ∧ x.box ⊆ V.box ∧
      (∃ W, T.Opens W ∧ V.Opens W) ∧ (∃ W, U.Opens W ∧ V.Opens W) := by
  obtain ⟨b,x,h,m⟩ := g.draw (T.τ.roots ∪ U.τ.roots)
  have t := h.mono Finset.subset_union_left
  have k {T : D.Stage} (o : S.Opens T) (j : Supply T.τ.roots b) :
      ∃ W, T.Opens W ∧ (S.plus b).Opens W := by
    refine ⟨_,T.opens j,?_⟩
    obtain ⟨a,i,rfl⟩ := o
    rw [plus_comm]
    exact opens _ (S.add_supply i (j.dis.mono_left (right_sub ..)).symm)
  exact ⟨_,x,S.opens (t.mono o.roots),m,k o t,k p (h.mono Finset.subset_union_right)⟩

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Value -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {l : P.Lot}

/-- Assigned value of a lot at a state. -/
def value (S : D.Stage) (w : D.Stage → D.Draw l → ℝ) : ℝ :=
  if _h : Enough S.box l then
    Classical.epsilon (fun p => ∃ T, ∃ x : D.Draw l, S.Opens T ∧ x.box ⊆ T.box ∧ w T x = p)
  else 0

lemma value_empty (w : D.Stage → D.Draw l → ℝ) (h : ¬ Enough S.box l) :
    S.value w = 0 := dite_eq_right h

structure Coherent (w : D.Stage → D.Draw l → ℝ) : Prop where
  stable {S T : D.Stage} (g : S.Safe) (o : S.Opens T) {x : D.Draw l}
    (a : x.box ⊆ S.box) : w T x = w S x
  equal {S : D.Stage} (g : S.Safe) {x y : D.Draw l} (a : x.box ⊆ S.box) (b : y.box ⊆ S.box)
    {π} (t : S.Sends x y π) : w S x = w S y

lemma Coherent.join (R : D.Ready) {w : D.Stage → D.Draw l → ℝ} (c : Coherent w)
    (g : S.State) {T U : D.Stage} (o : S.Opens T) (p : S.Opens U)
    {x y : D.Draw l} (a : x.box ⊆ T.box) (b : y.box ⊆ U.box)
    (j : ∃ W, T.Opens W ∧ U.Opens W) : w T x = w U y := by
  obtain ⟨W,i,k⟩ := j

  rw [← c.stable (g.toSafe.opens R o) i a, ← c.stable (g.toSafe.opens R p) k b]
  have a' := a.trans i.sub
  have b' := b.trans k.sub
  have G := g.opens R (o.trans i)
  obtain ⟨_,t⟩ := G.symm.draw a' b'
  exact c.equal G.toSafe a' b' t

lemma State.value (R : D.Ready) (g : S.State) {w : D.Stage → D.Draw l → ℝ}
    (c : Coherent w) (o : S.Opens T) {x : D.Draw l} (a : x.box ⊆ T.box) :
    S.value w = w T x := by
  have h := o.enough.mp (x.enough a)
  have j : ∃ U, ∃ y : D.Draw l, S.Opens U ∧ y.box ⊆ U.box ∧ w U y = S.value w := by
    rw [Stage.value,dite_eq_left h]
    exact Classical.epsilon_spec (p := fun p => ∃ U, ∃ y : D.Draw l, S.Opens U ∧ y.box ⊆ U.box ∧ w U y = p)
      ⟨_,T,x,o,a,rfl⟩
  obtain ⟨U,y,p,b,e⟩ := j
  obtain ⟨_,_,q,m,i,k⟩ := o.bridge p h
  rw [← e,c.join R g p q b m k,c.join R g o q a m i]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Receipt -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

def blanks (l : P.Lot) := l.total (fun s => if owned s then 0 else (1 : ℝ))

lemma blanks_le (l : P.Lot) : blanks l ≤ l.size := by
  unfold blanks SlotList.total
  calc
    _ ≤ ∑ _i : l.I, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by dsimp; split <;> simp)
    _ = _ := by simp [SlotList.size]

lemma toll_nn (s : P.W.Slot) : 0 ≤ toll s := by
  cases s with
  | aux => exact P.cost_nn _
  | key k =>
    simp only [toll]
    cases k.stamp.source
    · exact le_refl (0:ℝ)
    · exact P.cost_nn _

structure Receipt (w : P.Wallet) (l : P.Lot) (u : P.Wallet) : Prop extends w.Move l u where
  papers : u.ink ≤ w.ink + blanks l

namespace Receipt
variable {w u v : P.Wallet} {l m n : P.Lot} {t : P.Port} {hero : Bool}

lemma with_mint (r : Receipt w l u) (g : w.Mint u t hero 1)
    (h : w.Has (l.prod m)) : u.Has ((SlotList.single (.key t)).prod m) := by
  intro k nt
  have s := h k nt
  have a := r.shelf k
  rw [needs_prod] at s
  rw [needs_prod,needs_single]
  split
  · next e =>
      cases Catalog.Slot.key.inj e
      have f := g.fresh
      have c := g.copies
      omega
  · omega

lemma with_mint_extra (r : Receipt w l u) (g : w.Mint u t hero 1)
    (h : w.Has ((l.prod m).prod n)) :
    u.Has (((SlotList.single (.key t)).prod m).prod n) := by
  suffices s : w.Has (l.prod (m.prod n)) by

    exact (r.with_mint g s).of_bag (by simp [SlotList.bag_prod,add_assoc])
  exact h.of_bag (by simp [SlotList.bag_prod,add_assoc])

lemma then_mint (r : Receipt w l u) (g : w.Mint u t hero 1)
    (s : Receipt u ((SlotList.single (.key t)).prod m) v) :
    w.Move (l.prod m) v where
  shelf k := by
    have a := r.shelf k
    have b := s.shelf k
    rw [needs_prod]
    rw [needs_prod,needs_single] at b
    split at b
    · next e =>
        cases Catalog.Slot.key.inj e
        rw [g.fresh]
        exact Nat.zero_le _
    omega
  ink := by
    refine s.papers.trans ((add_le_add_left r.papers _).trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl (le_trans ?_ (blanks_le _))
    have own : owned (P := P) (.key t) := Port.not_native_of_source g.source
    simp [blanks,SlotList.total_prod,SlotList.total_single,own]
  spent := by
    refine s.spent.trans ((add_le_add_left r.spent _).trans ?_)
    simp [Lot.bill,SlotList.total_prod,SlotList.total_single,toll,g.source,add_assoc]
  cold A h :=
    (s.cold A (r.with_mint_extra g h)).trans (r.cold A (by
      intro k n; have u := h k n
      simp only [needs_prod] at u ⊢
      omega))
  wire b i h :=
    (s.wire b i (r.with_mint_extra g h)).trans (r.wire b i (by
      intro k n; have u := h k n
      simp only [needs_prod] at u ⊢
      omega))

end Receipt
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_TestCast -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section
variable {Ω F : Type} {P Q : Flow.Ports} (e : P = Q)

private def tcast (e : P = Q) : Test P Ω → Test Q Ω :=
  cast (congrArg (Test · Ω) e)

private lemma lift_zero : tcast e (0 : Test P Ω) = 0 := by cases e; rfl

private lemma lift_add (T U : Test P Ω) :
    tcast e (T+U) = tcast e T + tcast e U := by cases e; rfl

private lemma lift_mono {T U : Test P Ω} (h : T ≤ U) :
    tcast e T ≤ tcast e U := by cases e; exact h

private lemma lift_pull (T : Test P Ω) (f : F → Ω) :
    tcast e (T.pull f) = (tcast e T).pull f := by cases e; rfl

private lemma lift_stitch {T U : Test P Ω} {C : Exact Ω} (h : T.Stitch C U) :
    (tcast e T).Stitch C (tcast e U) := by cases e; exact h

private lemma lift_exact (d) (f : Ω → F) :
    tcast e (Test.exact d f) = Test.exact d f := by cases e; rfl

end

variable (D) (v : Option P.K.V) {Ω F : Type}

@[simp] lemma test_zero : D.test v (0 : Test _ Ω) = 0 := lift_zero (D.ports v)

lemma test_add (T U : Test _ Ω) :
    D.test v (T+U) = D.test v T + D.test v U := lift_add (D.ports v) _ _

lemma test_mono {T U : Test (P.K.ports v) Ω} (h : T ≤ U) :
    D.test v T ≤ D.test v U := lift_mono (D.ports v) h

lemma test_pull (T : Test _ Ω) (f : F → Ω) :
    D.test v (T.pull f) = (D.test v T).pull f := lift_pull (D.ports v) T f

lemma test_stitch {T U : Test (P.K.ports v) Ω} {C : Exact Ω} (h : T.Stitch C U) :
    (D.test v T).Stitch C (D.test v U) := lift_stitch (D.ports v) h

lemma test_exact (d) (f : Ω → F) :
    D.test v (Test.exact d f) = Test.exact d f := lift_exact (D.ports v) _ _

lemma test_sum {I : Type*} (s : Finset I) (T : I → Test _ Ω) :
    D.test v (∑ i ∈ s, T i) = ∑ i ∈ s, D.test v (T i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih => rw [Finset.sum_insert n,Finset.sum_insert n,test_add,ih]

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Observe -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Draw

variable {l : P.Lot} (c : Ctx P.W.Sym) {S : D.Stage}

/-- Joint slot signal in context coordinates. -/
def read (x : D.Draw c.toSlotList) : E.Ω → c.Ω :=
  fun w => c.symbols.symm (fun i => x.sig i w)

@[simp] lemma sym_read (x : D.Draw c.toSlotList) (i) :
    c.sym i ∘ x.read c = x.sig i := by ext; simp [read,Ctx.sym]

lemma read_eq (x : D.Draw c.toSlotList) (f : E.Ω → c.Ω)
    (h : ∀ i, c.sym i ∘ f = x.sig i) : x.read c = f :=
  funext fun _ => c.symbols.injective (funext fun i =>
    congrFun ((x.sym_read c i).trans (h i).symm) _)

lemma live (x : D.Draw c.toSlotList) (a : x.box ⊆ S.box) : S.τ.Live S.foot (x.read c) :=
  Live.map (Live.pi (f := fun w i => x.sig i w)
    (fun i => .le (S.in_foot (a (x.mem i))))) c.symbols.symm

lemma sends {x y : D.Draw c.toSlotList} {π} (t : S.Sends x y π) :
    x.read c ∘ π.act = y.read c :=
  (y.read_eq c _ (fun i => by rw [← Function.comp_assoc, sym_read, t.sig])).symm

def starts (x : D.Draw l) (s : l.I → ℝ) := ∑ i, tap (x.sig i) (s i)

lemma starts_const (x : D.Draw l) (t) : x.starts (fun _ => t) = tray x.box t :=
  (x.tray_box _).symm

@[simp] lemma starts_zero (x : D.Draw l) : x.starts 0 = tray x.box := x.starts_const _

@[simp] lemma starts_stamp (x : D.Draw l) (s t) :
    (x.starts s).stamp t = tray x.box t := by simp [starts,tray_box]

/-- Block, on the tickets of this draw. -/
def film {Q : Flow.Ports} (A : Block P.W.Sym Q) (x : D.Draw A.slots) : Test Q E.Ω :=
  (A.c.reveals A.s + A.t).pull (x.read A.c)

/-- Block in the arena mode. -/
def showAt (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :=
  D.test v (x.film A)

lemma show_pull (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :
    x.showAt v A = (D.test v (A.c.reveals A.s + A.t)).pull (x.read A.c) :=
  test_pull ..

lemma show_starts (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :
    x.showAt v A = widen (x.starts A.s) + (D.test v A.t).pull (x.read A.c) := by
  rw [show_pull,test_add,Test.add_pull,Ctx.reveals,test_sum,Test.sum_pull,starts,map_sum]
  simp [test_exact]

lemma film_cold (A : Cold P) (x : D.Draw A.slots) :
    x.film A = x.starts A.s + A.t.pull (x.read A.c) := by
  simp [film,starts,Ctx.reveals]

end Draw

namespace Stage

variable (S : D.Stage)

def watch (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :=
  widen (S.base x.box) + x.showAt v A

def price (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :=
  S.τ.q (D.mode v) (S.watch v A x)

def block (A : Cold P) (x : D.Draw A.slots) : Exact E.Ω :=
  S.base x.box + x.film A

lemma watch_cold (A : Cold P) (x : D.Draw A.slots) :
    S.watch none A x = S.block A x := by
  rw [watch,block]
  exact congrArg (· + x.film A) (by show (widen _ : Exact E.Ω) = _; simp)

variable {S} (v : Option P.K.V) (A : Block P.W.Sym (P.K.ports v)) {l : P.Lot}

lemma opened {x : D.Draw l} (a : x.box ⊆ S.box) (s) :
    (S.base x.box + x.starts s).stamp 0 = S.foot := by
  rw [Test.add_stamp,base_stamp,Draw.starts_stamp,S.restore a]

lemma Safe.start_good (g : S.Safe) {x : D.Draw l} (a : x.box ⊆ S.box) (s) :
    S.τ.Good (S.base x.box + x.starts s) :=
  g.good.transfer (.blind (by rw [opened a,foot_stamp])) (.blind (by rw [opened a,foot_stamp]))

lemma Safe.watch_valid (g : S.Safe) {x : D.Draw A.slots} (a : x.box ⊆ S.box) :
    S.τ.Valid (D.mode v) (S.watch v A x) := by
  rw [watch,Draw.show_starts, ← add_assoc, ← map_add]

  exact (g.start_good a _).valid_pull
    ((x.live A.c a).trans (.blind (by rw [opened a,foot_stamp]))) _

lemma Safe.block_good (g : S.Safe) (A : Cold P) {x : D.Draw A.slots} (a : x.box ⊆ S.box) :
    S.τ.Good (S.block A x) := by
  rw [block,Draw.film_cold, ← add_assoc]
  exact (g.start_good a _).add ((Live.pull (x.live A.c a) _).trans
    (.blind (by rw [opened a,foot_stamp])))

lemma coherent_price (R : D.Ready) :
    Coherent (fun S : D.Stage => S.price v A) where
  stable {S T} g o x a := by
    have U := g.watch_valid v A a
    have W := (g.opens R o).watch_valid v A (a.trans o.sub)
    obtain ⟨c,h,rfl⟩ := o
    have d := g.dis h
    have e : (S.plus c).watch v A x = S.watch v A x + widen (tray c) := by
      rw [watch, base_shift S d (d.mono_left a),map_add, add_right_comm, watch]
    unfold price
    rw [e] at W ⊢
    exact h.q R U ((Test.widen_mono (S.y_base _)).trans Test.fst_le) W
  equal {S} _ x y a b π t := by
    have h := S.τ.q_perm π (S.watch v A x)
    rw [t.τ, watch, Test.add_pull, Draw.show_pull, Test.pull_pull, Draw.sends _ t] at h

    rw [Test.widen_pull,t.base a b, ← Draw.show_pull, ← Draw.show_pull] at h
    exact h.symm

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Beam -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section


namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section
variable {g : Grid} {α β : Shape g}

abbrev left (x : E.Ω → (α.prod β).Label) : E.Ω → α.Label := fun w r => (x w r).1
abbrev right (x : E.Ω → (α.prod β).Label) : E.Ω → β.Label := fun w r => (x w r).2
abbrev zip (x : E.Ω → α.Label) (y : E.Ω → β.Label) : E.Ω → (α.prod β).Label :=
  fun w r => (x w r,y w r)

lemma live_left {τ : E.Trace} {A} {x : E.Ω → (α.prod β).Label} (l : τ.Live A x) :
    τ.Live A (left x) := Live.map l (fun z r => (z r).1)

lemma live_right {τ : E.Trace} {A} {x : E.Ω → (α.prod β).Label} (l : τ.Live A x) :
    τ.Live A (right x) := Live.map l (fun z r => (z r).2)

lemma live_zip {τ : E.Trace} {A} {x : E.Ω → α.Label} {y : E.Ω → β.Label}
    (l : τ.Live A x) (m : τ.Live A y) :
    τ.Live A (zip x y) := Live.map₂ l m (fun z q r => (z r,q r))

end

variable {α β : Shape P.g}

lemma typed_left (R : D.Ready) {x} (h : D.machine.Typed (α.prod β) x) :
    D.machine.Typed α (left x) :=
  R.works.typed_map h (LinearMap.fst ..)

lemma typed_right (R : D.Ready) {x} (h : D.machine.Typed (α.prod β) x) :
    D.machine.Typed β (right x) :=
  R.works.typed_map h (LinearMap.snd ..)

namespace Draw

variable (a : Bundle P.W α) (b : Bundle P.W β) {S : D.Stage}

def beam (x : D.Draw a.slots) : E.Ω → α.Label := x.read a.ctx

@[simp] lemma beam_coord (x : D.Draw a.slots) (i w r) :
    a.coords (x.beam a w r) i = x.sig i w r :=
  congrFun (congrFun (x.sym_read a.ctx i) w) r

lemma beam_eq (x : D.Draw a.slots) (f : E.Ω → α.Label)
    (h : ∀ w r i, a.coords (f w r) i = x.sig i w r) :
    x.beam a = f :=
  funext fun w => funext fun r => a.coords.injective <| funext fun i =>
    (x.beam_coord ..).trans (h w r i).symm

lemma live_beam (x : D.Draw a.slots) (m : x.box ⊆ S.box) :
    S.τ.Live S.foot (x.beam a) := x.live a.ctx m

lemma typed_beam (R : D.Ready) (g : S.Safe) (x : D.Draw a.slots) (m : x.box ⊆ S.box) :
    D.machine.Typed α (x.beam a) := by
  have h : D.machine.Typed (a.l.bundle P.W) (fun w r i => x.sig i w r) :=
    R.works.typed_pi (x := x.sig) (fun i => g.type (m (x.mem i)))
  have e : x.beam a = (fun w r => a.coords.symm (fun i => x.sig i w r)) :=
    x.beam_eq a _ (fun _ _ _ => by rw [LinearEquiv.apply_symm_apply])
  rw [e]
  exact R.works.typed_map h a.coords.symm.toLinearMap

lemma sends_beam {x y : D.Draw a.slots} {π} (t : S.Sends x y π) :
    x.beam a ∘ π.act = y.beam a := sends a.ctx t

def duo (x : D.Draw a.slots) (y : D.Draw b.slots) (d : Disjoint x.box y.box) :
    D.Draw (a.prod b).slots where
  atSlot := Sum.rec x.atSlot y.atSlot
  inj := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (x.inj h)
    · exact (((dis_iff x y).mp d) i j h).elim
    · exact (((dis_iff x y).mp d) j i h.symm).elim
    · exact congrArg Sum.inr (y.inj h)

@[simp] lemma duo_box (x : D.Draw a.slots) (y : D.Draw b.slots) (d) :
    (duo a b x y d).box = x.box ∪ y.box := by
  ext; rw [mem_iff, Finset.mem_union, mem_iff, mem_iff]; exact Sum.exists

lemma duo_beam (x : D.Draw a.slots) (y : D.Draw b.slots) (d) :
    (duo a b x y d).beam (a.prod b) = zip (x.beam a) (y.beam b) := by
  apply beam_eq
  rintro w r (i|i)
  · exact x.beam_coord a i w r
  · exact y.beam_coord b i w r

lemma solo_beam {t : P.Port} (p : D.Tag (.key t)) :
    beam (Bundle.single P.W t) (single p) = p.sig :=
  beam_eq _ _ _ (fun _ _ _ => rfl)

lemma beam_to_tray (x : D.Draw a.slots) (d) :
    tray x.box d ≤ tap (x.beam a) d := by
  rw [x.tray_box]
  rw [Test.sum_le]
  intro i _
  exact Test.exact_le.mpr (fun w z t => funext fun r => by
    rw [← x.beam_coord a, ← x.beam_coord a, t.eq le_rfl])

lemma tray_to_beam (x : D.Draw a.slots) (d) :
    tap (x.beam a) d ≤ tray x.box d :=
  Test.exact_le.mpr (fun w z t => funext fun r =>
    a.coords.injective (funext fun i => by
      rw [x.beam_coord,x.beam_coord]; exact congrFun (t.eq (in_tray (x.mem i) d)) r))

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Wire -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {I K : Shape P.g}

def fuel (S : D.Stage) := (Seat.exists_fresh D.machine.fuel S.τ.roots).choose

lemma fuel_fresh (S : D.Stage) : S.fuel.root ∉ S.τ.roots :=
  (Seat.exists_fresh _ _).choose_spec

def wireAt (S : D.Stage) (f : E.Seat D.machine.fuel)
    (x y : E.Ω → I.Label) :=
  (S.Fueled f).H (S.burner f) (y - D.machine.T f I x)

variable {x y x' y' : E.Ω → I.Label} {π : E.Perm}

lemma Motion.wireAt (R : D.Ready) (t : S.Motion π)
    (foot : S.foot.pull π.act = S.foot)
    (ty : D.machine.Typed I x)
    (i : x ∘ π.act = x') (j : y ∘ π.act = y')
    (f : E.Seat D.machine.fuel) :
    S.wireAt f x y = S.wireAt (f.perm π) x' y' := by
  have h := (S.Fueled f).H_perm π (S.burner f) (y - D.machine.T f I x)
  unfold Fueled burner at h
  rw [perm_enlarge,t.τ,Perm.push_singleton,Test.add_pull,Test.exact_pull,foot] at h
  unfold Stage.wireAt
  rw [← i, ← j, R.works.symmetry _ _ _ _ ty]
  exact h.symm

lemma Safe.wireAt (R : D.Ready) (g : S.Safe)
    (ty : D.machine.Typed I x) (lx : S.τ.Live S.foot x) (ly : S.τ.Live S.foot y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ S.τ.roots) :
    S.wireAt S.fuel x y = S.wireAt f x y := by
  obtain ⟨σ,h,e⟩ := Perm.exists_map_avoiding S.τ.roots
    (fun _ : Unit => S.fuel.root) (fun _ => f.root)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => S.fuel_fresh) (fun _ => m) (fun _ => rfl)
  conv_rhs => rw [← S.fuel.perm_of_root σ f (h ())]
  exact (g.motion_congr .one e).wireAt R (g.good.based.fixed e) ty
    ((Live.on lx g.good.based).fixed e) ((Live.on ly g.good.based).fixed e) _

variable (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)

def channel (S : D.Stage) (d : D.Draw (b.prod i).slots) :=
  S.wireAt S.fuel (right (left (d.beam (b.prod i)))) (right (d.beam (b.prod i)))

lemma Safe.channel (R : D.Ready) (g : S.Safe)
    {d : D.Draw (b.prod i).slots} (a : d.box ⊆ S.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ S.τ.roots) :
    channel b i S d =
      S.wireAt f (right (left (d.beam (b.prod i)))) (right (d.beam (b.prod i))) :=
  g.wireAt R (typed_right R (typed_left R (d.typed_beam _ R g a)))
    (live_right (live_left (d.live_beam _ a))) (live_right (d.live_beam _ a)) m

lemma coherent_channel (R : D.Ready) :
    Coherent (D := D) (channel b i) where
  stable {S T} g o x a := by
    rw [g.channel b i R a (f := T.fuel) (fun m => T.fuel_fresh (o.roots m))]
    exact g.burn_opens R o T.fuel_fresh (burn_live R
      (typed_right R (typed_left R (x.typed_beam _ R g a)))
      (live_right (x.live_beam _ a)) (live_right (live_left (x.live_beam _ a))))
  equal {S} g x y a m π t := by
    have n : (S.fuel.perm π).root ∉ S.τ.roots := by
      rw [Seat.root_perm, ← t.toMotion.roots, Perm.mem_push]
      exact S.fuel_fresh
    rw [g.channel b i R m n]
    apply t.toMotion.wireAt R t.foot (typed_right R (typed_left R (x.typed_beam _ R g a)))
    · rw [← Draw.sends_beam _ t]; rfl
    · rw [← Draw.sends_beam _ t]; rfl

/-- The wallet at this state. -/
def wallet (S : D.Stage) : P.Wallet where
  shelf := S.shelf
  ink := S.ink
  spent := D.spent S.τ
  q q := S.value (fun T => T.price q.v ⟨q.c,q.s,q.t⟩)
  wire a c := S.value (channel a c)

lemma wallet_has (S : D.Stage) (l) : S.wallet.Has l ↔ Enough S.box l := .rfl

/-- Stage realizing a state, with supplies as necessary. -/
structure Model (S T : D.Stage) : Prop where
  ready : D.Ready
  state : S.State
  opens : S.Opens T

lemma Model.sound (g : S.Model T) : T.Sound := g.state.opens g.ready g.opens

lemma Model.more (g : S.Model T) {U} (o : T.Opens U) : S.Model U :=
  ⟨g.ready,g.state,g.opens.trans o⟩

lemma State.model (R : D.Ready) (g : S.State) : S.Model S := ⟨R,g,.refl⟩

lemma State.draw (R : D.Ready) (g : S.State) {l} (h : S.wallet.Has l) :
    ∃ T, ∃ x : D.Draw l, S.Model T ∧ x.box ⊆ T.box := by
  obtain ⟨T,x,o,a⟩ := availability.mpr ((S.wallet_has _).mp h)
  exact ⟨T,x,⟨R,g,o⟩,a⟩

lemma Model.cost (g : S.Model T) (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots)
    (a : x.box ⊆ T.box) :
    S.wallet.q.cost v A = T.τ.q (D.mode v) (T.watch v A x) :=
  g.state.value g.ready (coherent_price v A g.ready) g.opens a

lemma Model.cold (g : S.Model T) (A : Cold P) (x : D.Draw A.slots) (a : x.box ⊆ T.box) :
    S.wallet.cold A = T.τ.p (T.block A x) := by
  rw [← watch_cold]
  exact g.cost none A x a

lemma Model.wire (g : S.Model T) (d : D.Draw (b.prod i).slots) (a : d.box ⊆ T.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    S.wallet.wire b i =
      T.wireAt f (right (left (d.beam (b.prod i)))) (right (d.beam (b.prod i))) :=
  (g.state.value g.ready (coherent_channel b i g.ready) g.opens a).trans
    (g.sound.toSafe.channel b i g.ready a m)

lemma Model.wire_two (g : S.Model T) (x : D.Draw b.slots) (y : D.Draw i.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    S.wallet.wire b i = T.wireAt f (right (x.beam b)) (y.beam i) := by
  rw [g.wire b i (Draw.duo b i x y d) (by rw [Draw.duo_box]; exact Finset.union_subset mx my) m, Draw.duo_beam]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Draft -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

/-- Exact purchase: every ticket added in T is consumed by x. -/
structure Draft (S T : D.Stage) {l : P.Lot} (x : D.Draw l) : Prop extends S.Model T where
  sub : x.box ⊆ T.box
  clean : T.box \ x.box ⊆ S.box

variable {S T : D.Stage} {l : P.Lot} {x : D.Draw l}

lemma State.draft (R : D.Ready) (g : S.State) (h : S.wallet.Has l) :
    ∃ T, ∃ x : D.Draw l, S.Draft T x := by
  obtain ⟨a,x,k,s⟩ := ((S.wallet_has _).mp h).draw S.τ.roots
  refine ⟨S.plus (a ∩ x.box), x, ?_, ?_, ?_⟩
  · exact ⟨R,g,S.opens (k.sub Finset.inter_subset_left)⟩
  · intro z m
    simp [box_plus,m]
    exact (Finset.mem_union.mp (s m))
  · rw [box_plus]
    intro z
    simp
    tauto

namespace Draft
lemma precise (d : S.Draft T x) :
    ∃ a, Supply S.τ.roots a ∧ T = S.plus a ∧ a ⊆ x.box := by
  obtain ⟨a,k,rfl⟩ := d.opens
  refine ⟨a,k,rfl,fun z m => by_contra fun n => ?_⟩
  exact Finset.disjoint_right.mp (d.state.dis k) m
    (d.clean (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ m,n⟩))

lemma spent (d : S.Draft T x) : D.spent T.τ ≤ D.spent S.τ + l.bill := by
  obtain ⟨a,k,rfl,s⟩ := d.precise
  refine (spent_plus d.ready k).trans (add_le_add le_rfl ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => toll_nn _)).trans ?_
  rw [x.sum_box]; exact le_rfl

lemma papers (d : S.Draft T x) : T.ink ≤ S.ink + blanks l := by
  obtain ⟨a,k,rfl,s⟩ := d.precise
  let f (z : D.Ticket) := if owned z.slot then (0 : ℝ) else 1
  refine add_le_add le_rfl ?_
  calc
    (a.card : ℝ) = ∑ _z ∈ a, (1 : ℝ) := by simp
    _ = ∑ z ∈ a, f z := Finset.sum_congr rfl fun z m => (ite_eq_right (k.fresh z m).free).symm
    _ ≤ ∑ z ∈ x.box, f z := Finset.sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by
      unfold f; split <;> simp
    _ = blanks l := x.sum_box f

end Draft
end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Mist -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

def Mist {A : Type} [AddCommGroup A] (x y : E.Ω → A) : Prop :=
  ∀ (τ : E.Trace) (d : ℝ), τ.May (tap (x-y) d) 0

namespace Mist

variable {A : Type} [AddCommGroup A] {x y z v : E.Ω → A}

lemma refl (x : E.Ω → A) : Mist x x :=
  fun _ _ => .le (Test.exact_le.mpr (by rw [sub_self]; exact fun _ _ _ => rfl))

lemma symm (h : Mist x y) : Mist y x :=
  fun τ d => (h τ d).down (by
    rw [← neg_sub]
    exact Test.exact_le.mpr fun _ _ a => congrArg Neg.neg (a.eq le_rfl))

lemma trans (h : Mist x y) (j : Mist y z) : Mist x z := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by rw [show x-z = (x-y)+(y-z) by abel]; exact Test.tap_add Test.fst_le Test.snd_le)

lemma add (h : Mist x y) (j : Mist z v) : Mist (x+z) (y+v) := by
  intro τ d
  have p := (h τ d).add (j τ d)
  rw [add_zero] at p
  exact p.down (by
    rw [show x+z-(y+v) = (x-y)+(z-v) by abel]; exact Test.tap_add Test.fst_le Test.snd_le)

lemma sub (h : Mist x y) (j : Mist z v) : Mist (x-z) (y-v) := by
  intro τ d
  have p := (h τ d).add (j τ d)

  rw [add_zero] at p
  exact p.down (by
    rw [show x-z-(y-v) = (x-y)-(z-v) by abel]; exact Test.tap_sub Test.fst_le Test.snd_le)

lemma may (h : Mist x y) (τ : E.Trace) (d) : τ.May (tap x d) (tap y d) :=
  ((h τ d).up Test.nonneg).keep.down (Test.tap_of_sub _ Test.snd_le Test.fst_le)

lemma H (h : Mist x y) {τ : E.Trace} {G} (g : τ.Good G)
    (lx : τ.Live G x) (ly : τ.Live G y) : τ.H G x = τ.H G y :=
  le_antisymm
    (by simpa using g.H_compare lx ly ((h.may τ 1).up Test.snd_le))
    (by simpa using g.H_compare ly lx ((h.symm.may τ 1).up Test.snd_le))

lemma tap (h : Mist x y) {τ : E.Trace} {d e : ℝ} {G}
    (p : τ.May (tap y d) G e) : τ.May (tap x d) G e := by simpa using (h.may τ d).trans p

end Mist

variable {α β γ : Shape P.g}

namespace Ready

lemma typed_zip (R : D.Ready) {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed β y) :
    D.machine.Typed (α.prod β) (zip x y) := by
  let c : Bool → Shape P.g := fun b => cond b β α
  let z : ∀ b, E.Ω → (c b).Label
    | false => x
    | true => y
  exact R.works.typed_map (R.works.typed_pi (α := c) (x := z)
    (by rintro (_|_); exact hx; exact hy))
    (β := α.prod β) ((LinearMap.proj false).prod (LinearMap.proj true))

lemma T_map (R : D.Ready) (f) {x} (hx : D.machine.Typed α x) (a : α.Hom β) :
    Mist (D.machine.T f β (fun w r => a (x w r)))
      (fun w r => a (D.machine.T f α x w r)) :=
  fun τ d => R.works.linearity f hx a d τ

lemma T_left (R : D.Ready) (f) {x} (h : D.machine.Typed (α.prod β) x) :
    Mist (D.machine.T f _ (left x)) (left (D.machine.T f _ x)) :=
  R.T_map f h (β := α) (LinearMap.fst ..)

lemma T_right (R : D.Ready) (f) {x} (h : D.machine.Typed (α.prod β) x) :
    Mist (D.machine.T f _ (right x)) (right (D.machine.T f _ x)) :=
  R.T_map f h (β := β) (LinearMap.snd ..)

variable {x y : E.Ω → α.Label}

lemma typed_add (R : D.Ready) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    D.machine.Typed α (x + y) :=
  R.works.typed_map (R.typed_zip hx hy) (β := α) (LinearMap.fst .. + LinearMap.snd ..)

lemma typed_sub (R : D.Ready) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    D.machine.Typed α (x - y) :=
  R.works.typed_map (R.typed_zip hx hy) (β := α) (LinearMap.fst .. - LinearMap.snd ..)

lemma T_add (R : D.Ready) (f) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    Mist (D.machine.T f α (x + y)) (D.machine.T f α x + D.machine.T f α y) := by
  have h := R.typed_zip hx hy
  let a : (α.prod α).Hom α := LinearMap.fst .. + LinearMap.snd ..
  have i := R.T_map f h a
  have eq (z : E.Ω → (α.prod α).Label) :
      (fun w r => a (z w r)) = left z + right z := rfl
  rw [eq,eq] at i
  exact i.trans (((R.T_left f h).add (R.T_right f h)).symm)

lemma T_sub (R : D.Ready) (f) (hx : D.machine.Typed α x) (hy : D.machine.Typed α y) :
    Mist (D.machine.T f α (x - y)) (D.machine.T f α x - D.machine.T f α y) := by
  have h := R.typed_zip hx hy
  let a : (α.prod α).Hom α := LinearMap.fst .. - LinearMap.snd ..
  have i := R.T_map f h a
  have eq (z : E.Ω → (α.prod α).Label) :
      (fun w r => a (z w r)) = left z - right z := rfl
  rw [eq,eq] at i
  exact i.trans (((R.T_left f h).sub (R.T_right f h)).symm)

end Ready
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Split -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section
variable {g : Grid} {J : Type} [Finite J] {α : J → Shape g}

abbrev cell (x : E.Ω → (Shape.pi α).Label) (i : J) : E.Ω → (α i).Label :=
  fun w r => x w r i

lemma live_cell {x : E.Ω → (Shape.pi α).Label} (i : J) {τ : E.Trace} {G}
    (l : τ.Live G x) : τ.Live G (cell x i) := Live.map l (fun v r => v r i)

end

variable {J : Type} [Fintype J] {I K : J → Shape P.g}

lemma Ready.typed_cell (R : D.Ready) {x} (h : D.machine.Typed (.pi I) x) (i : J) :
    D.machine.Typed (I i) (cell x i) := R.works.typed_map h (β := I i) (LinearMap.proj i)

lemma Ready.T_cell (R : D.Ready) (f) {x} (h : D.machine.Typed (.pi I) x) (i : J) :
    Mist (D.machine.T f (I i) (cell x i)) (cell (D.machine.T f _ x) i) :=
  R.T_map f h (β := I i) (LinearMap.proj i)

namespace Stage

variable {S : D.Stage}

lemma Safe.wire_pi (R : D.Ready) (g : S.Safe)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ S.τ.roots)
    {x y : E.Ω → (Shape.pi I).Label}
    (ty : D.machine.Typed _ x) (lx : S.τ.Live S.foot x) (ly : S.τ.Live S.foot y) :
    S.wireAt f x y ≤ ∑ i, S.wireAt f (cell x i) (cell y i) := by
  let v := y - D.machine.T f (Shape.pi I) x
  let z (w : E.Ω) (i) := cell v i w
  have G := g.burn m
  have live := burn_live R (f := f) ty ly lx
  have L : (S.Fueled f).Live (S.burner f) z := Live.pi (fun i => live_cell i live)
  have cost : (S.Fueled f).H (S.burner f) v ≤ (S.Fueled f).H (S.burner f) z :=
    G.H_mono L (fun _ _ e => funext fun r => funext fun i => congrFun (congrFun e i) r)
  refine cost.trans ((G.H_pi (f := z) (fun i => live_cell i live)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  exact ((Mist.refl (cell y i)).sub (R.T_cell f ty i).symm).H G
    (live_cell i live) (burn_live R (R.typed_cell ty i) (live_cell i ly) (live_cell i lx)) |>.le

end Stage

namespace Draw

lemma cell_pi (b : ∀ j, Bundle P.W (I j))
    (x : D.Draw (.pi fun j => (b j).slots)) (j) :
    cell (x.beam (.pi b)) j = (x.nth j).beam (b j) := by
  symm; apply beam_eq
  intro w r i
  exact x.beam_coord (.pi b) ⟨j,i⟩ w r

lemma fuse (b : ∀ j, Bundle P.W ((K j).prod (I j)))
    (x : D.Draw (.pi fun j => (b j).slots)) (j) :
    zip (cell (left (x.beam (.fuse b))) j) (cell (right (x.beam (.fuse b))) j) =
      (x.nth j).beam (b j) := by
  symm; apply beam_eq
  intro w r i
  exact x.beam_coord (.fuse b) ⟨j,i⟩ w r

lemma right_fuse (b : ∀ j, Bundle P.W ((K j).prod (I j)))
    (x : D.Draw (.pi fun j => (b j).slots)) (j) :
    cell (right (x.beam (.fuse b))) j = right ((x.nth j).beam (b j)) :=
  congrArg right (x.fuse b j)

end Draw

namespace Stage

variable {S : D.Stage}

lemma State.wire_pi (R : D.Ready) (g : S.State)
    (b : ∀ j, Bundle P.W ((K j).prod (I j))) (i : ∀ j, Bundle P.W (I j))
    (h : S.wallet.Has ((Bundle.fuse b).slots.prod (Bundle.pi i).slots)) :
    S.wallet.wire (.fuse b) (.pi i) ≤ ∑ j, S.wallet.wire (b j) (i j) := by
  obtain ⟨T,p,t,m⟩ := g.draw R h
  obtain ⟨x,y,d,rfl⟩ := Draw.unpair
    (l := .pi (fun j => (b j).slots)) (m := .pi (fun j => (i j).slots)) p
  rw [Draw.pair_box, Finset.union_subset_iff] at m
  have safe := t.sound.toSafe
  rw [t.wire_two (.fuse b) (.pi i) x y m.1 m.2 d T.fuel_fresh]
  refine (safe.wire_pi R T.fuel_fresh
    (typed_right R (x.typed_beam (.fuse b) R safe m.1)) (live_right (x.live_beam (.fuse b) m.1))
    (y.live_beam (.pi i) m.2)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Draw.right_fuse, Draw.cell_pi]
  exact (t.wire_two (b j) (i j) (x.nth j) (y.nth j) ((x.nth_sub _).trans m.1)
    ((y.nth_sub _).trans m.2) (d.mono (x.nth_sub _) (y.nth_sub _)) T.fuel_fresh).ge

lemma State.wire_nil (R : D.Ready) (g : S.State)
    {K : Shape P.g} (b : Bundle P.W (K.prod (.empty _))) (h : S.wallet.Has b.slots) :
    S.wallet.wire b (.nil _) ≤ 0 := by
  obtain ⟨T,x,t,m⟩ := g.draw R h
  let y : D.Draw (Bundle.nil P.W).slots := ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩
  have e : y.box = ∅ := Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))
  rw [t.wire_two b (.nil _) x y m (by simp [e]) (by simp [e]) T.fuel_fresh]
  exact ((t.sound.toSafe.burn T.fuel_fresh).H_zero
    (fun _ _ => funext fun _ => funext fun i => Empty.elim i)).le

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Slide -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section

variable {g : Grid} {α β : Shape g}
    {a : E.Ω → (α.prod β).Label} {x : E.Ω → α.Label} {y : E.Ω → β.Label}
    {X : Exact E.Ω} {d : ℝ}

lemma tap_left (h : tap a d ≤ X) : tap (left a) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun r => by unfold left; rw [t.eq h]
lemma tap_right (h : tap a d ≤ X) : tap (right a) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun r => by unfold right; rw [t.eq h]
lemma tap_zip (l : tap x d ≤ X) (r : tap y d ≤ X) : tap (zip x y) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun _ => by unfold zip; rw [t.eq l,t.eq r]
lemma of_zip_left (y : E.Ω → β.Label) (h : tap (zip x y) d ≤ X) : tap x d ≤ X :=
  tap_left h
lemma of_zip_right (x : E.Ω → α.Label) (h : tap (zip x y) d ≤ X) : tap y d ≤ X :=
  tap_right h
lemma tap_zero : tap (0 : E.Ω → α.Label) d ≤ X :=
  Test.exact_le.mpr fun _ _ _ => rfl

end

variable {α : Shape P.g} {T : D.Stage}

lemma err_nn (s : P.W.Slot) : 0 ≤ werr s := by
  cases s with
  | key k => exact k.stamp.nn
  | aux => simp only [werr]; exact inv_nonneg.mpr P.s.H_pos.le

lemma we_nn (a : Bundle P.W α) : 0 ≤ we a := Finset.sum_nonneg fun _ _ => err_nn _

namespace Stage

lemma Sound.slide_many (g : T.Sound) {a} (m : a ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.Bid none (T.base a + tray a d) (∑ x ∈ a, (d * wrate x.slot + werr x.slot)) := by
  induction a using Finset.induction_on with
  | empty =>
    have z : T.τ.p T.foot = 0 := by simpa using g.good.zero
    simpa [z] using g.good.bid
  | @insert x a n ih =>
    obtain ⟨j,k⟩ := Finset.insert_subset_iff.mp m
    have b := (g.slide j d).bid.mono (g.linear x j d h)
    rw [Finset.sum_insert n]
    refine b.stitch (ih k) (.add (.retain_plain ?_ ?_) (.sum ?_))
    · exact (T.base_le_base (by simp)).trans Test.fst_le
    · rw [base_stamp]
      exact (T.base_le_base (by simp)).trans Test.fst_le
    · intro y i
      rcases Finset.mem_insert.mp i with rfl|p
      · exact .tap d 0 Test.snd_le ((T.in_base j n).trans Test.fst_le) (by simp)
      exact .tap 0 d ((T.in_base (k p) (by simp; grind)).trans Test.fst_le)
        ((in_tray p d).trans Test.snd_le) (by simp)

end Stage
namespace Draw
variable (a : Bundle P.W α) (x : D.Draw a.slots)

lemma at_zero (m : x.box ⊆ T.box) : tap (x.beam a) ≤ T.foot :=
  (x.tray_to_beam a 0).trans ((tray_mono m _).trans Test.snd_le)

lemma at_side (m : x.box ⊆ T.box) {s} (d : Disjoint x.box s) :
    tap (x.beam a) ≤ T.base s :=
  (x.tray_to_beam a 0).trans (by rw [← T.base_union m d.symm]; exact Test.snd_le)

lemma reset (m : x.box ⊆ T.box) : T.foot ≤ T.base x.box + tap (x.beam a) := by
  rw [← T.restore m]
  exact add_le_add le_rfl (x.beam_to_tray a 0)

lemma slide_good (g : T.Safe) (m : x.box ⊆ T.box) (d) :
    T.τ.Good (T.base x.box + tap (x.beam a) d) :=
  g.good.transfer (.blind (by
    simpa [tap] using Test.both (T.base_le x.box) (x.at_zero a m)))
    (.blind (by simpa [tap] using x.reset a m))

lemma slide (g : T.Sound) (m : x.box ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.Bid none (T.base x.box + tap (x.beam a) d) (d * wr a + we a) := by
  have b := g.slide_many m h
  rw [x.sum_box,Finset.sum_add_distrib,← Finset.mul_sum] at b
  exact b.down (add_le_add le_rfl (x.tray_to_beam a d))

lemma slide_price (g : T.Sound) (m : x.box ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.p (T.base x.box + tap (x.beam a) d) ≤ d * wr a + we a :=
  (x.slide a g m h).cold (x.slide_good a g.toSafe m d)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_DPI -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {g : Grid} {K I : Shape g} {τ : E.Trace} {A G : Exact E.Ω}
  {x y : E.Ω → (K.prod I).Label}

lemma dpi (s : A.stamp 0 = A) (g : τ.Good G)
    (top : A + tap x ≤ G.stamp 0) (bottom : G.stamp 0 ≤ A + tap x)
    {p : ℝ} (b : τ.Bid none (A + tap x (-1) + tap (right x)) p)
    (l : τ.Live A y) :
    τ.H G (right x - right y) ≤ τ.H G (x-y) + p := by
  have L : τ.Live G (x-y) := by
    apply Live.map₂ (f := x) (g := y) (k := (· - ·))
    · exact .blind (by simpa using Test.snd_le.trans top)
    · exact l.trans (.blind (by rw [s]; exact Test.fst_le.trans top))
  have b := b.free (Live.at_depth l 0) (by rw [s]; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])
  have b := (g.H_bid L).stitch (E := E) (v := none) (T := A + tap (x-y) + tap (right (x-y)) 1) b (by
    refine .add (.add (.retain_plain ?_ ?_) ?_) ?_
    · exact (Test.fst_le.trans top).trans Test.fst_le
    · rw [s]; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]
    · exact .tap 1 (-1) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])
        (Test.tap_sub (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by apply Test.subtap (e := 0) <;> first | solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft] | norm_num)) (by norm_num)
    · exact .tap 1 0 (tap_right (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))
        (Test.tap_sub (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (tap_right (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))) (by norm_num))

  have b := b.free (Live.at_depth l 0) (by rw [s]; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])
  refine (b.down ?_).boundH g (live_right L)
  exact Test.both (bottom.trans (Test.both (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])
    (Test.tap_of_sub y (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])))) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])

namespace Draw

variable {K I : Shape P.g} (a : Bundle P.W (K.prod I))
  {T : D.Stage} (x : D.Draw a.slots)

lemma light_good (g : T.Safe) (mx : x.box ⊆ T.box) (s d) :
    T.τ.Good (T.base x.box + tap (x.beam a) s + tap (right (x.beam a)) d) :=
  (x.slide_good a g mx s).transfer
    (.add (.le le_rfl) (.blind (by
      rw [Test.add_stamp]; exact (tap_right le_rfl).trans Test.snd_le)))
    (.le Test.fst_le)

lemma light (g : T.Sound) (mx : x.box ⊆ T.box) {s d : ℝ} (h : |s| ≤ 1) (k : s ≤ d) :
    T.τ.p (T.base x.box + tap (x.beam a) s + tap (right (x.beam a)) d) ≤
      s * wr a + we a + (d-s) * T.τ.H T.foot (right (x.beam a)) := by
  exact ((x.slide a g mx h).extend (by
      simpa using (show T.τ.Knows (T.base x.box + tap (x.beam a) s) T.foot from
        .add (.le (T.base_le _)) (Live.tap (x.live_beam a mx) _)))
    g.good (live_right (x.live_beam a mx)) (tap_right Test.snd_le) d k).cold
    (x.light_good a g.toSafe mx s d)

lemma light_lower (g : T.Sound) (mx : x.box ⊆ T.box) :
    T.τ.H T.foot (right (x.beam a)) ≤
      T.τ.p (T.base x.box + tap (x.beam a) (-1) + tap (right (x.beam a))) + (wr a + we a) := by

  have b := x.slide a g mx (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [one_mul] at b
  refine ((x.light_good a g.toSafe mx (-1) 0).bid.stitch b ?_).boundH g.good
    (live_right (x.live_beam a mx))
  rw [T.foot_stamp]
  exact .add (.down (.add (.retain_plain (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by rw [T.base_stamp]; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))
    (.tap (-1) 1 (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by norm_num))) (x.reset a mx))
    (.tap 0 1 (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (tap_right (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])) (by simp))

lemma light_price (g : T.Sound) (mx : x.box ⊆ T.box) :
    T.τ.p (T.base x.box + tap (x.beam a) (-1) + tap (right (x.beam a))) ≤
      -wr a + we a + T.τ.H T.foot (right (x.beam a)) := by
  simpa using x.light a g mx (s := -1) (d := 0) (by norm_num) (by norm_num)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Reverse -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Ready

variable (R : D.Ready) {α : Shape P.g}

lemma trampoline (R : D.Ready) (h : α.vol ≤ P.s.H) (f)
    {x} (hx : D.machine.Typed α x) {b : ℝ} (hb : |b| ≤ 1) :
    Trampoline f (D.machine.dummy α) x (D.machine.T f α x)
      (fun z => D.machine.T f α z.sym)
      (D.machine.delay * b) b α.vol (P.s.fee α.vol) (2 * P.s.dust) where
  xknown := R.works.known _ _ _ hx
  pknown z := R.works.known _ _ _ (R.works.dummy_typed _ z)
  copy z τ := by
    simpa using R.works.capacity _ _ (R.typed_add hx (R.works.dummy_typed _ z))
      0 1 zero_le_one τ
  active z ne := R.active α h f z ne
  forward z τ := by
    have hz := R.works.dummy_typed α z
    exact (R.T_add f hx hz).symm.tap
      ((R.forward α h f _ (R.typed_add hx hz) 1 b τ).mono
        (mul_le_mul_of_nonneg_right (by rw [abs_one];linarith only [hb]) (show 0 ≤ P.s.dust from inv_nonneg.mpr P.s.H_pos.le)))
  up z τ := by
    have j := R.forward α h f _ (R.works.dummy_typed _ z) 1 0 τ
    rw [add_zero,mul_zero,abs_one,abs_zero] at j
    exact j.mono (by linarith only [show 0 ≤ P.s.dust from inv_nonneg.mpr P.s.H_pos.le])
  down z τ := by
    have j := R.forward α h f _ (R.works.dummy_typed _ z) (-1) (-b) τ

    rw [← neg_add,mul_neg,abs_neg,abs_neg,abs_one] at j
    exact j.mono (mul_le_mul_of_nonneg_right (by linarith only [hb]) (show 0 ≤ P.s.dust from inv_nonneg.mpr P.s.H_pos.le))

lemma reverse (R : D.Ready) (h : α.vol ≤ P.s.H) {x} (hx : D.machine.Typed α x)
    {τ : E.Trace} {G} (g : τ.Good G) (l : τ.Live G x)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G x ≤ (τ.enlarge {f.root}).H (G + tap f.sym) (D.machine.T f α x) +
      7 * P.s.fee α.vol := by
  have b := (R.trampoline h f hx (b := 0) (by norm_num)).bounce τ m
    (G.stamp 0) (g.read l 0)
  rw [mul_zero, zero_mul,add_zero,add_zero] at b
  change τ.H G x ≤ _ at b
  refine b.trans (add_le_add ?_ (by
    have fee : P.s.dust ≤ P.s.fee α.vol :=
      le_add_of_nonneg_right (div_nonneg α.vol_nonneg (pow_nonneg (Nat.cast_nonneg _) _))
    linarith only [fee]))
  let B := G + tap f.sym
  have k := f.add_good g m 0
  have i := Live.enlarge_left l {f.root} (tap f.sym)
  have j : (τ.enlarge {f.root}).Live B (D.machine.T f α x) :=
    (R.works.known _ _ _ hx _).trans (.add i (.le Test.snd_le))
  rw [add_right_comm _ (tap x), add_right_comm _ (tap x)]
  have eq : G.stamp 0 + tap f.sym = B.stamp 0 := by simp [B]
  rw [eq]
  exact ((k.H_bid j).free (Live.at_depth i 0) Test.fst_le).cold
    ((k.read j 1).tap (i.trans (.blind (by simp))) 0)

lemma reverse_diff (R : D.Ready) (h : α.vol ≤ P.s.H)
    {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed α y)
    {τ : E.Trace} {G} (g : τ.Good G) (lx : τ.Live G x) (ly : τ.Live G y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G (x-y) ≤
      (τ.enlarge {f.root}).H (G + tap f.sym) (D.machine.T f α x - D.machine.T f α y) +
      7 * P.s.fee α.vol := by
  have t {z} (hz : D.machine.Typed α z) (l : τ.Live G z) :
      (τ.enlarge {f.root}).Live (G + tap f.sym) (D.machine.T f α z) :=
    (R.works.known _ _ _ hz _).trans (.add (Live.enlarge_left l _ _) (.le Test.snd_le))
  have u := R.typed_sub hx hy
  have v : τ.Live G (x-y) := Live.map₂ lx ly (· - ·)
  exact (R.reverse h u g v m).trans (add_le_add
    ((R.T_sub f hx hy).H (f.add_good g m _) (t u v) (Live.map₂ (t hx lx) (t hy ly) (· - ·))).le le_rfl)

end Ready
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Triangle -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma stamp_good {τ : E.Trace} {X Y : Exact E.Ω}
    (g : τ.Good X) (e : Y.stamp 0 = X.stamp 0) : τ.Good Y :=
  g.transfer (.blind e.le) (.blind e.ge)

lemma triangle {τ : E.Trace} {F : Type} [AddCommGroup F] {x y z : E.Ω → F}
    {A G : Exact E.Ω} (s : A.stamp 0 = A)
    (e : G = A + tap z) (g : τ.Good G) (lx : τ.Live A x) (ly : τ.Live A y) :
    τ.H G (x-y) ≤ τ.H G (z-x) + τ.H G (z-y) + τ.p (A + tap z (-1)) := by
  subst G
  have lz : τ.Live (A + tap z) z := .le Test.snd_le
  have p : τ.Live (A + tap z) (z-x) := Live.map₂ lz (lx.up Test.fst_le) (· - ·)
  have q : τ.Live (A + tap z) (z-y) := Live.map₂ lz (ly.up Test.fst_le) (· - ·)
  have r : τ.Live A (x-y) := Live.map₂ lx ly (· - ·)
  have L := (g.H_bid (Live.pair p q)).mono (g.H_pair p q)
  rw [Test.add_stamp,s] at L
  have N : τ.Bid none (A + tap z (-1)) _ :=
    (stamp_good g (by simp)).bid
  have N := N.free (Live.at_depth r 0) (s.le.trans Test.fst_le)

  have N := N.free (Live.at_depth p (-1)) (by
    simp only [Test.add_stamp,Test.exact_stamp]
    exact (add_le_add ((Test.stamp_le_stamp _ (by norm_num : (-1:ℝ) ≤ 0)).trans s.le)
      le_rfl).trans Test.fst_le)
  let J := A + tap (x-y) 1 + tap (z-x) 0
  have B := L.stitch (E := E) (v := none) (T := J) N (by
    refine Test.Stitch.add (.add (.retain_plain (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by rw [s]; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])) ?_) ?_
    · refine Test.Stitch.tap 1 0 ?_ (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by norm_num)
      apply le_trans _ Test.snd_le
      refine Test.exact_le.mpr (fun _ _ t => ?_)
      rw [show x-y = (z-y) - (z-x) by abel]
      exact congrArg (fun p => p.2 - p.1) (t.eq le_rfl)
    · refine Test.Stitch.tap 1 (-1) ?_ Test.snd_le (by norm_num)
      apply le_trans _ Test.snd_le
      exact Test.exact_le.mpr (fun _ _ t => congrArg Prod.fst (t.eq le_rfl)))
  have B := B.free (Live.at_depth lx 0) (by rw [s]; unfold J; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])
  refine (B.down ?_).boundH g (r.up Test.fst_le)
  rw [Test.add_stamp,s,Test.exact_stamp]
  unfold J
  exact Test.both (Test.both (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (Test.tap_of_sub x (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Tab -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

/-- Bid with viability from reference test. Convenient for repeated extensions. -/
structure Tab (τ : E.Trace) (G X : Exact E.Ω) (x : ℝ) : Prop where
  good : τ.Good G
  bid : τ.Bid none X x
  known : τ.Knows X G

namespace Tab

variable {τ : E.Trace} {G X Y Z : Exact E.Ω} {x y : ℝ} {F : Type} {f : E.Ω → F}

lemma mono (h : Tab τ G X x) (l : x ≤ y) : Tab τ G X y :=
  ⟨h.good,h.bid.mono l,h.known⟩

lemma down (h : Tab τ G X x) (l : Y ≤ X) : Tab τ G Y x :=
  ⟨h.good,h.bid.down l,h.known.down l⟩

lemma append (h : Tab τ G X x) (m : τ.May Y Z y) (l : Z ≤ X)
    (k : τ.Knows Y G) : Tab τ G (X + Y) (x+y) :=
  ⟨h.good,h.bid.use m l,h.known.add k⟩

lemma extendOne (h : Tab τ G X x) (k : τ.Live G f) (l : tap f ≤ X) :
    Tab τ G (X + tap f 1) (x + τ.H G f) :=
  ⟨h.good,h.bid.extendOne (by simpa using h.known) h.good k l,h.known.add (Live.tap k 1)⟩

/-- Stitch something onto this bid. -/
lemma grow (h : Tab τ G X x) (b : τ.Bid none Y y) (m : G.stamp 0 ≤ Y)
    (s : X.Stitch Y Z) (k : τ.Knows Z G) : Tab τ G (X+Z) (x+y) :=

  ⟨h.good,h.bid.preserve b m (by simpa using h.known) s,h.known.add k⟩

end Tab
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end
