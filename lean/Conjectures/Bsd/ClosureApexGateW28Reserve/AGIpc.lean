import Conjectures.Bsd.ClosureApexGateW28Reserve.AGScaleBounds
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase30
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase31
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- Fee bounds used for the arm and the charge comparison. -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
variable (s : Scale)

theorem ipc_large : (1000000:ℝ) ≤ s.G := by exact_mod_cast s.G_lower

theorem ipc_fee_lb {v : ℝ} (hv : 0 ≤ v) : s.dust ≤ s.fee v :=
  le_add_of_nonneg_right (div_nonneg hv (by positivity))

theorem ipc_fee_nn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ s.fee v :=
  s.dust_nn.trans (s.ipc_fee_lb hv)

theorem ipc_fee_left {u : ℝ} (hu : 0 ≤ u) (v : ℝ) : s.fee v ≤ s.fee (u+v) :=
  (add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_left hu) (by positivity)))

theorem ipc_fee_small {v : ℝ} (hv : 0 ≤ v) :
    26 * s.fee v ≤ s.G * s.fee v :=
  mul_le_mul_of_nonneg_right ((by norm_num : (26:ℝ) ≤ 1000000).trans s.ipc_large) (s.ipc_fee_nn hv)

theorem ipc_fee_sum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    26 * s.fee v ≤ s.G * s.fee (u+v) :=
  (s.ipc_fee_small hv).trans (mul_le_mul_of_nonneg_left (s.ipc_fee_left hu v) (Nat.cast_nonneg _))

theorem ipc_B : (s.l : ℝ) * (21 * s.B) ≤ s.G := by
  have h : (21:ℝ) ≤ s.l := by exact_mod_cast (show 21 ≤ s.l from (by decide : 21 ≤ 1000000).trans s.l_lower)
  have k : (s.l : ℝ)^3 ≤ s.L :=
    (pow_le_pow_right₀ s.l_one (by decide : (3:ℕ) ≤ 32)).trans s.l_le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h s.B_le s.B_pos.le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans ?_
  rw [← pow_two,← pow_succ']
  exact k.trans s.L_G

end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- OAI.NumberTheory.EllipticRank.IPC.Cut -/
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

structure Cut (D : Expedition E P) where
  take : D.Box
  give : D.Box
  prop : Finset E.Root
  freeze : Exact E.Ω

namespace Cut

variable (C : D.Cut) (T : D.Stage)

def keep := T.box \ C.take

def hold := T.base C.take + tray C.give

def foyer := T.τ.enlarge C.prop

def tape := C.freeze + C.hold T

def charge := (C.foyer T).p (C.tape T)
def rebate := ∑ v, P.K.wt v * (C.foyer T).gain (C.tape T) (D.place v)

def post : D.Stage :=
  ⟨(C.foyer T).step C.freeze (C.hold T), C.keep T ∪ C.give, T.ink⟩

structure Feasible : Prop where
  take : C.take ⊆ T.box
  sep : ∀ x ∈ T.box, ∀ y ∈ C.give, x.slot ≠ y.slot
  owned : ∀ y ∈ C.give, owned y.slot
  typed : ∀ y ∈ C.give, typed y.tag
  sites : sites C.give ⊆ (C.foyer T).roots
  dis : Disjoint T.τ.roots C.prop
  ht : (∑ r ∈ C.prop, r.ht) = 0
  out : (C.foyer T).Knows (C.freeze + tray C.give)
    (tray C.take + rootsTest C.prop 0)
  recover : (C.foyer T).Knows (tray C.take + rootsTest C.prop 0)
    (C.freeze + tray C.give)

structure Sound : Prop extends C.Feasible T where
  linear : ∀ x ∈ C.give, (C.post T).Linear x
  absorb {t : P.Port} (h : t.stamp.hero = false) {x y : D.Tag (.key t)}
    (hx : x.ticket ∈ C.give) (hy : y.ticket ∈ C.give) (ne : x.ticket ≠ y.ticket) :
    (C.post T).Absorbs x y
  stable (π : E.Perm) (fix : ∀ x ∈ C.take, x.sig ∘ π.act = x.sig)
    (extra : Set.EqOn π.root id C.prop) :
    C.freeze.pull π.act = C.freeze ∧ (∀ x ∈ C.give, x.sig ∘ π.act = x.sig)
  swaps {s} {x y : D.Tag s} (hx : x.ticket ∈ C.give) (hy : y.ticket ∈ C.give)
    (ne : x.ticket ≠ y.ticket) : ∃ π, (C.post T).Switch x y π

lemma sub : C.keep T ⊆ T.box := Finset.sdiff_subset

lemma save : C.keep T ⊆ (C.post T).box := Finset.subset_union_left
lemma mint : C.give ⊆ (C.post T).box := Finset.subset_union_right
lemma take_dis : Disjoint (C.keep T) C.take := Finset.sdiff_disjoint

lemma roots : T.τ.roots ⊆ (C.post T).τ.roots := left_sub ..
lemma post_roots : (C.post T).τ.roots = (C.foyer T).roots := rfl
lemma extends_pre : T.τ.Extends (C.foyer T) := extends_left ..
lemma extends_post : (C.foyer T).Extends (C.post T).τ := extends_step ..

@[simp] lemma hold_stamp : (C.hold T).stamp 0 = C.hold T := by simp [hold]
@[simp] lemma hold_dil (s) : (C.hold T).dil s = C.hold T := by simp [hold]

lemma tape_dil (s) : (C.tape T).dil s = C.freeze.dil s + C.hold T := by simp [tape]
lemma order_eq : order C.freeze (C.hold T) = C.tape T := by simp [order,tape]
lemma charge_eq : (C.foyer T).charge C.freeze (C.hold T) = C.charge T := by
  simp [Trace.charge,order_eq,charge]

lemma y : tap D.y.sym ≤ C.tape T :=
  (T.y_base _).trans ((Test.fst_le (T := tray C.give)).trans Test.snd_le)

namespace Feasible
variable {C T}

lemma apart (h : C.Feasible T) : Disjoint T.box C.give :=
  Finset.disjoint_left.mpr fun _ a b => h.sep _ a _ b rfl

lemma give_dis (h : C.Feasible T) : Disjoint (C.keep T) C.give :=
  h.apart.mono_left (C.sub T)

lemma base (h : C.Feasible T) : (C.post T).base C.give = T.base C.take := by
  have e : (C.post T).box \ C.give = C.keep T := by
    ext x
    simp [post]
    exact fun hx => Finset.disjoint_left.mp h.give_dis hx
  rw [Stage.base,e]; rfl

lemma foot (h : C.Feasible T) : (C.post T).foot = C.hold T := by
  rw [← Stage.restore _ (C.mint T),h.base]; rfl

lemma good (h : C.Feasible T) (g : T.Safe) : (C.foyer T).Good (C.tape T) := by
  have g' := g.good.enlarge (good_roots _ 0) h.dis
  rw [← T.restore h.take, add_assoc] at g'
  rw [tape,hold,add_left_comm]
  exact g'.transfer
    (.add (.le Test.fst_le) (h.out.up Test.snd_le))
    (.add (.le Test.fst_le) (h.recover.up Test.snd_le))

lemma ready (h : C.Feasible T) (g : T.Safe) : (C.foyer T).Ready C.freeze (C.hold T) :=
  h.good g

lemma safe (h : C.Feasible T) (g : T.Safe) : (C.post T).Safe where
  y := C.roots T g.y
  good := h.foot ▸ (h.ready g).after
  typed x m := (Finset.mem_union.mp m).elim
    (fun n => g.typed x (C.sub T n)) (h.typed x)
  sites := by
    change Expedition.sites (_ ∪ _) ⊆ _
    rw [sites_union]
    exact Finset.union_subset ((sites_mono (C.sub T)).trans (g.sites.trans (C.roots T))) h.sites

lemma spent (h : C.Feasible T) : D.spent (C.post T).τ = D.spent T.τ - C.rebate T := by
  rw [Expedition.spent,Expedition.spent,C.post_roots]
  rw [show (C.foyer T).roots = _ from roots_enlarge T.τ C.prop,Finset.sum_union h.dis,h.ht]
  simp [post,rebate,earned_step,C.order_eq,show (C.foyer T).earned = T.τ.earned from rfl,
    mul_add, Finset.sum_add_distrib, ← sub_sub]

end Feasible
end Cut

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Through -/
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

open Stage
namespace Cut
variable {C : D.Cut} {T : D.Stage}

lemma larger (C : D.Cut) (T : D.Stage) (s) :
    (C.foyer T).enlarge s = (T.τ.enlarge s).enlarge C.prop := enlarge_comm ..

namespace Feasible

variable {s : Finset E.Root}

lemma larger_dis (h : C.Feasible T) (d : Disjoint (C.foyer T).roots s) :
    Disjoint (T.τ.enlarge s).roots C.prop := by
  rw [roots_enlarge]
  exact Disjoint.sup_left h.dis (d.symm.mono_right (right_sub ..))

lemma through_more (h : C.Feasible T) (g : T.Safe) (d : Disjoint (C.foyer T).roots s)
    {X Y} (v : (T.τ.enlarge s).Good X) (w : ((C.post T).τ.enlarge s).Good Y)
    (l : tray C.take ≤ X) (r : Y ≤ X + tray C.give) :
    ((C.post T).τ.enlarge s).p Y ≤ (T.τ.enlarge s).p X := by
  have b : ((C.foyer T).enlarge s).Bid none (X + rootsTest C.prop 0) ((T.τ.enlarge s).p X) := by
    rw [C.larger]
    have j := good_roots C.prop 0
    simpa [v.enlarge_p j (h.larger_dis d),(by simpa using j.zero :
      (start C.prop).p (rootsTest C.prop 0) = 0)] using (v.enlarge j (h.larger_dis d)).bid

  have k := (h.out.persist (extends_left _ s)).may 0
  simp at k
  have u := b.free k (add_le_add l le_rfl)

  have u' : ((C.foyer T).enlarge s).Bid none (C.freeze.dil 0 + Y) ((T.τ.enlarge s).p X) := by
    refine u.down (Test.add_le.mpr ⟨?_,r.trans (add_le_add Test.fst_le Test.snd_le)⟩)
    simpa using (Test.fst_le.trans Test.snd_le :
      C.freeze.stamp 0 ≤ (X + rootsTest C.prop 0) + (C.freeze.stamp 0 + tray C.give))

  have e : _ = (C.post T).τ.enlarge s :=
    (h.ready g).step_enlarge (good_roots _ 0) d
  rw [← e] at w ⊢
  simpa using u'.peel_cold w

lemma through (h : C.Feasible T) (g : T.Safe)
    {X Y} (v : T.τ.Good X) (w : (C.post T).τ.Good Y)
    (l : tray C.take ≤ X) (r : Y ≤ X + tray C.give) :
    (C.post T).τ.p Y ≤ T.τ.p X := by
  simpa using h.through_more g (s := ∅) (by simp) (by simpa) (by simpa) l r

lemma stress (h : C.Feasible T) (g : T.Safe) :
    (C.post T).τ.p (C.post T).stress ≤ T.τ.p T.stress := by
  refine h.through g g.stress ((h.safe g).stress) ((tray_mono h.take 0).trans Test.snd_le) ?_
  simp only [Stage.stress,post,tray_union h.give_dis,← add_assoc]
  exact add_le_add (add_le_add le_rfl (tray_mono (C.sub T) 0)) le_rfl

lemma replace (h : C.Feasible T) (g : T.Safe) {a} (m : a ⊆ C.keep T) {Z : Exact E.Ω}
    (v : T.τ.Good (T.base a + Z))
    (w : (C.post T).τ.Good ((C.post T).base a + Z)) :
    (C.post T).τ.p ((C.post T).base a + Z) ≤ T.τ.p (T.base a + Z) := by
  refine h.through g v w ?_ ?_
  · rw [← T.base_union h.take ((C.take_dis T).mono_left m)]
    exact Test.snd_le.trans Test.fst_le
  rw [← (C.post T).base_union (C.mint T) (h.give_dis.mono_left m), add_right_comm _ Z]
  refine add_le_add (add_le_add (add_le_add le_rfl (tray_mono ?_ 0)) le_rfl) le_rfl
  intro x p
  obtain ⟨b,n⟩ := Finset.mem_sdiff.mp p
  rw [Finset.mem_union,not_or] at n
  exact Finset.mem_sdiff.mpr ⟨C.sub T ((Finset.mem_union.mp b).resolve_right n.2),n.1⟩

lemma linear (h : C.Feasible T) (g : T.Sound)
    {x} (m : x ∈ C.keep T) : (C.post T).Linear x := by
  intro t s
  exact (h.replace g.toSafe (Finset.singleton_subset_iff.mpr m)
    (g.slide (C.sub T m) t) ((h.safe g.toSafe).slide (C.save T m) t)).trans (g.linear _ (C.sub T m) t s)

lemma burn (h : C.Feasible T) (g : T.Safe)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ (C.post T).τ.roots)
    {F : Type} {x : E.Ω → F} (l : (T.Fueled f).Live (T.burner f) x)
    (r : ((C.post T).Fueled f).Live ((C.post T).burner f) x) :
    ((C.post T).Fueled f).H ((C.post T).burner f) x ≤
      (T.Fueled f).H (T.burner f) x := by
  rw [H,H,burner_stamp,burner_stamp]
  have n : f.root ∉ T.τ.roots := fun p => m (C.roots T p)
  refine h.through_more g (Finset.disjoint_singleton_right.mpr m)
    ((g.burn n).tap l 1) (((h.safe g).burn m).tap r 1)
    (((tray_mono h.take _).trans Test.snd_le).trans (Test.fst_le.trans Test.fst_le)) ?_
  rw [burner,burner,h.foot,add_right_comm _ _ (tray _),add_right_comm _ _ (tray _)]
  exact add_le_add (add_le_add (add_le_add (T.base_le _) le_rfl) le_rfl) le_rfl

lemma absorb (R : D.Ready) (h : C.Feasible T) (g : T.Safe)
    {t : P.Port} {x y : D.Tag (.key t)} (mx : x.ticket ∈ C.keep T) (my : y.ticket ∈ C.keep T)
    (a : T.Absorbs x y) : (C.post T).Absorbs x y := fun _ m =>
  (h.burn g m (g.burn_ticket R (C.sub T mx) (C.sub T my))
    ((h.safe g).burn_ticket R (C.save T mx) (C.save T my))).trans
    (a _ (fun p => m (C.roots T p)))

end Feasible
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Sides -/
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

open Stage
namespace Cut
variable {C : D.Cut} {T : D.Stage} {a : D.Box}

def Side (C : D.Cut) (T U : D.Stage) : Prop :=
  ∃ a, Supply (C.post T).τ.roots a ∧ U = T.plus a

lemma Side.refl : C.Side T T := ⟨∅,.empty,T.plus_empty.symm⟩

lemma supply (s : Supply (C.post T).τ.roots a) : Supply T.τ.roots a :=
  s.mono (C.roots T)

lemma foyer_plus (C : D.Cut) (T : D.Stage) (a : D.Box) :
    C.foyer (T.plus a) = (C.foyer T).enlarge (sites a) := (C.larger ..).symm

namespace Feasible
variable (h : C.Feasible T) (g : T.Safe) (s : Supply (C.post T).τ.roots a)

include h s

lemma plus : C.Feasible (T.plus a) := by
  have e : (C.foyer T).Extends (C.foyer (T.plus a)) := by
    rw [foyer_plus]; exact extends_left ..
  refine ⟨h.take.trans Finset.subset_union_left, ?_, h.owned, h.typed, h.sites.trans e.1,
    h.larger_dis s.dis,h.ht,h.out.persist e,h.recover.persist e⟩
  intro x m y n
  rcases Finset.mem_union.mp m with i | i
  · exact h.sep _ i _ n
  exact fun l => (s.fresh _ i).free (l ▸ h.owned y n)

include g

lemma apart_more : Disjoint C.take a := (g.dis (supply s)).mono_left h.take

lemma hold_more : C.hold (T.plus a) = C.hold T + tray a := by
  rw [hold,hold,T.base_shift (g.dis (supply s)) (h.apart_more g s),add_right_comm]

lemma tape_more : C.tape (T.plus a) = C.tape T + tray a := by
  rw [tape,tape,h.hold_more g s,add_assoc]

lemma keep_more : C.keep (T.plus a) = C.keep T ∪ a := by
  ext x
  simp [keep, box_plus]
  have k : x ∈ a → x ∉ C.take := fun m => Finset.disjoint_right.mp (h.apart_more g s) m
  tauto

lemma post_more (R : D.Ready) : C.post (T.plus a) = (C.post T).plus a := by
  refine Stage.ext ?_ ?_ rfl
  · change (C.foyer (T.plus a)).step _ _ = _
    rw [foyer_plus,h.hold_more g s]
    exact Supply.step (τ := C.foyer T) R s (h.ready g) (by rw [order_eq]; exact C.y T)
  · simp only [box_plus,post,h.keep_more g s]
    ac_rfl

end Feasible

namespace Side
variable {U : D.Stage}

lemma opens (o : C.Side T U) : T.Opens U := by
  obtain ⟨_,s,rfl⟩ := o; exact T.opens (supply s)

lemma feasible (o : C.Side T U) (h : C.Feasible T) : C.Feasible U := by
  obtain ⟨_,s,rfl⟩ := o; exact h.plus s

lemma post (o : C.Side T U) (R : D.Ready) (h : C.Feasible T) (g : T.Safe) :
    (C.post T).Opens (C.post U) := by
  obtain ⟨_,s,rfl⟩ := o; exact ⟨_, s, h.post_more g s R⟩

lemma charge (o : C.Side T U) (R : D.Ready) (h : C.Feasible T) (g : T.Safe) :
    C.charge U = C.charge T := by
  obtain ⟨_,s,rfl⟩ := o
  rw [Cut.charge,Cut.charge,foyer_plus,h.tape_more g s]
  exact Supply.p (τ := C.foyer T) R s (h.good g) (C.y T)

end Side
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Reflect -/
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

open Stage
namespace Cut
variable {C : D.Cut} {T : D.Stage}

private lemma fixed {τ : E.Trace} {π : E.Perm} (e : τ.perm π = τ)
    {A B : Exact E.Ω} (h : A.pull π.act = A) :
    (τ.step A B).perm π = τ.step A B := by
  refine Trace.ext (by simpa using congrArg Trace.roots e) ?_ rfl
  have r : τ.rows.map π.row = τ.rows := congrArg Trace.rows e
  simp only [perm,rows_step,List.map_cons,r]
  simp [Perm.row,h]

lemma motion {π : E.Perm} (m : T.Motion π) (e : π.push C.prop = C.prop)
    (f : C.freeze.pull π.act = C.freeze) : (C.post T).Motion π :=
  ⟨m.y,fixed (τ := C.foyer T) (by rw [foyer,perm_enlarge,m.τ,e]) f⟩

lemma Feasible.split (h : C.Feasible T) {s} {x y : D.Tag s}
    (a : x.ticket ∈ (C.post T).box) (b : y.ticket ∈ (C.post T).box) :
    (x.ticket ∈ C.keep T ∧ y.ticket ∈ C.keep T) ∨ (x.ticket ∈ C.give ∧ y.ticket ∈ C.give) :=
  pairs_split (fun _ m => h.sep _ (C.sub T m)) a b

namespace Sound

lemma symmetric (h : C.Sound T) (g : T.Sound) : (C.post T).Symmetric := by
  apply symmetric_of
  intro s x y a b
  rcases h.split a b with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨π,k,e⟩ := g.symm.avoiding g.toSafe (C.sub T a) (C.sub T b) h.dis

    obtain ⟨fix,stay⟩ := h.stable π (fun z m => k.fixed z (h.take m)
      (fun u => Finset.disjoint_left.mp (C.take_dis T) a (u ▸ m))
      (fun u => Finset.disjoint_left.mp (C.take_dis T) b (u ▸ m))) e
    refine ⟨π,motion k.toMotion (π.push_fixed e) fix,k.fst,k.snd,fun z m i j => ?_⟩
    exact (Finset.mem_union.mp m).elim (fun n => k.fixed z (C.sub T n) i j) (stay z)
  · by_cases u : x.ticket = y.ticket
    · cases Tag.ticket_injective u
      exact ⟨1,.refl⟩
    exact h.swaps a b u

lemma post_sound (R : D.Ready) (h : C.Sound T) (g : T.Sound) : (C.post T).Sound where
  toSafe := h.safe g.toSafe
  symm := h.symmetric g
  linear x m := (Finset.mem_union.mp m).elim (h.toFeasible.linear g) (h.linear x)
  absorb k _ _ a b ne := by
    rcases h.split a b with ⟨i,j⟩ | ⟨i,j⟩
    · exact h.toFeasible.absorb R g.toSafe i j (g.absorb k (C.sub T i) (C.sub T j) ne)
    exact h.absorb k i j ne
  ink := g.ink
  earned v := (g.earned v).trans ((h.ready g.toSafe).earned_le v)
  leak := (h.stress g.toSafe).trans g.leak

end Sound
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Deal -/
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

open Stage
namespace Cut

structure Deal (C : D.Cut) (S T : D.Stage) {l : P.Lot} (x : D.Draw l) : Prop where
  draft : S.Draft T x
  first : C.take = x.box
  sound : C.Sound T

structure Pair (C : D.Cut) (S V U : D.Stage) : Prop extends C.Feasible U where
  pre : S.Model U
  post : V.Model (C.post U)

variable {C : D.Cut} {S T U V : D.Stage} {l m : P.Lot} {x : D.Draw l}

namespace Pair

lemma left (_r : C.Pair S V U) {a} (h : a ⊆ C.keep U) : a ⊆ U.box := h.trans (C.sub U)
lemma right (_r : C.Pair S V U) {a} (h : a ⊆ C.keep U) : a ⊆ (C.post U).box := h.trans (C.save U)

lemma cold (r : C.Pair S V U) (A : Cold P) (y : D.Draw A.slots)
    (a : y.box ⊆ C.keep U) : V.wallet.cold A ≤ S.wallet.cold A := by
  rw [r.pre.cold A y (r.left a),r.post.cold A y (r.right a)]
  exact r.replace r.pre.sound.toSafe a (r.pre.sound.block_good A (r.left a))
    (r.post.sound.block_good A (r.right a))

variable {K I : Shape P.g}

lemma wire (r : C.Pair S V U) (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)
    (y : D.Draw (b.prod i).slots) (a : y.box ⊆ C.keep U) :
    V.wallet.wire b i ≤ S.wallet.wire b i := by
  have f := (C.post U).fuel_fresh
  rw [r.post.wire b i y (r.right a) f, r.pre.wire b i y (r.left a)
    (f := (C.post U).fuel) (fun m => f (C.roots U m))]
  have R := r.pre.ready
  have ty := typed_right R (typed_left R (y.typed_beam (b.prod i) R r.pre.sound.toSafe (r.left a)))
  have l := y.live_beam (b.prod i) (r.left a)
  have u := y.live_beam (b.prod i) (r.right a)
  exact r.burn r.pre.sound.toSafe f
    (burn_live R ty (live_right l) (live_right (live_left l)))
    (burn_live R ty (live_right u) (live_right (live_left u)))

end Pair
namespace Deal

lemma ready (d : C.Deal S T x) : D.Ready := d.draft.ready
lemma pre (d : C.Deal S T x) : T.Safe := d.draft.sound.toSafe
lemma feasible (d : C.Deal S T x) : C.Feasible T := d.sound.toFeasible

lemma state (d : C.Deal S T x) : (C.post T).State where
  toSound := d.sound.post_sound d.ready d.draft.sound
  stored z p := by
    rcases Finset.mem_union.mp p with a | b
    · rw [keep,d.first] at a
      exact d.draft.state.stored z (d.draft.clean a)
    exact d.sound.owned z b

lemma pair (d : C.Deal S T x) (o : C.Side T U) : C.Pair S (C.post T) U :=
  ⟨o.feasible d.feasible, d.draft.more o.opens,
    d.ready, d.state, o.post d.ready d.feasible d.pre⟩

lemma side (d : C.Deal S T x) (h : S.wallet.Has (l.prod m)) :
    ∃ U, ∃ y : D.Draw m, C.Side T U ∧ y.box ⊆ C.keep U := by
  have k : Enough (C.keep T) m := by
    rw [keep,d.first]
    exact (d.draft.opens.enough.mpr h).after x d.draft.sub
  obtain ⟨a,y,s,u⟩ := k.draw (C.post T).τ.roots
  exact ⟨T.plus a,y,⟨a,s,rfl⟩,by rwa [d.feasible.keep_more d.pre s]⟩

lemma spent (d : C.Deal S T x) :
    (C.post T).wallet.spent ≤ S.wallet.spent + l.bill - C.rebate T := by
  change D.spent _ ≤ _
  rw [d.feasible.spent]
  exact sub_le_sub d.draft.spent le_rfl

lemma mint (d : C.Deal S T x) (t : P.Port) (hero : Bool) (n : ℕ) (pos : 0 < n)
    (src : t.stamp.source = none) (h : t.stamp.hero = hero)
    (s : n ≤ stock C.give (.key t)) :
    S.wallet.Mint (C.post T).wallet t hero n where
  source := src
  hero := h
  copies := s.trans (stock_mono (C.mint T) _)
  fresh := by
    have p := stock_zero.not.mp (pos.trans_le s).ne'
    push Not at p
    obtain ⟨z,j,e⟩ := p
    exact stock_zero.mpr fun _ a b => d.feasible.sep _ (d.draft.opens.sub a) _ j (b.trans e.symm)

lemma receipt (d : C.Deal S T x) : Receipt S.wallet l (C.post T).wallet where
  shelf k := by
    refine (stock_mono d.draft.opens.sub (.key k)).trans ?_
    rw [← stock_sdiff d.feasible.take,show stock C.take (.key k) = needs l k by
      rw [d.first,x.stock_box,wanted_key]]
    exact Nat.add_le_add_right (stock_mono (C.save T) _) _
  papers := d.draft.papers
  ink := d.draft.papers.trans (add_le_add le_rfl (blanks_le l))
  spent := d.spent.trans (sub_le_self _ (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (P.wt_nn _) ((d.feasible.good d.pre).gain_nonneg _)))
  cold A h := by
    obtain ⟨_,_,o,a⟩ := d.side h
    exact (d.pair o).cold A _ a
  wire b i h := by
    rw [← Bundle.slots_prod] at h
    obtain ⟨_,y,o,a⟩ := d.side h
    exact (d.pair o).wire b i y a

end Deal
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Peel -/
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

lemma read_pull {c : Ctx P.W.Sym} {π : E.Perm} {x y : D.Draw c.toSlotList}
    (h : ∀ i, x.sig i ∘ π.act = y.sig i) :
    x.read c ∘ π.act = y.read c :=
  (y.read_eq c _ (fun i => by rw [← Function.comp_assoc,sym_read,h])).symm

lemma film_pull {Q : Flow.Ports} (A : Block P.W.Sym Q) {π : E.Perm} {x y : D.Draw A.slots}
    (h : ∀ i, x.sig i ∘ π.act = y.sig i) :
    (x.film A).pull π.act = y.film A := by rw [film,Test.pull_pull,read_pull h,film]

variable (A : Cold P) (x : D.Draw A.slots)

lemma knows_film (τ : E.Trace) : τ.Knows (x.film A) (tray x.box) :=
  Live.pull (Live.map (Live.pi (f := fun w i => x.sig i w)
    (fun i => .le (in_tray (x.mem i) _))) A.c.symbols.symm) _

lemma of_film (τ : E.Trace) : τ.Knows (tray x.box) (x.film A) :=
  .blind (by rw [film_cold,Test.add_stamp,starts_stamp,tray_stamp]; exact Test.fst_le)

def peel : D.Cut := ⟨x.box,∅,∅,x.film A⟩

lemma peel_sound {T : D.Stage} (m : x.box ⊆ T.box) : (x.peel A).Sound T where
  take := m
  out := by simpa [peel] using x.knows_film A ((x.peel A).foyer T)
  recover := by simpa [peel] using x.of_film A ((x.peel A).foyer T)

  stable π f _ := ⟨x.film_pull A (fun i => f _ (x.mem i)), by simp [peel]⟩
  sep := by simp [peel]
  owned := by simp [peel]
  typed := by simp [peel]
  sites := by simp [peel]
  dis := by simp [peel]
  ht := by simp [peel]
  linear := by simp [peel]
  absorb := by simp [peel]
  swaps := by simp [peel]

end Draw

namespace Cut
open Stage
variable {C : D.Cut} {S V U : D.Stage}

lemma secant {t k} {Y}
    (b : (C.foyer U).Bid none (C.freeze.dil t + Y) k) (g : (C.post U).τ.Good Y) :
    (C.post U).τ.p Y ≤ k - t * C.charge U := by
  rw [← C.charge_eq]
  exact b.peel_cold g

lemma Pair.secant (r : C.Pair S V U) (B : Cold P) (y : D.Draw B.slots)
    (m : y.box ⊆ (C.post U).box) {t k}
    (b : (C.foyer U).Bid none (C.freeze.dil t + (C.post U).block B y) k) :
    V.wallet.cold B ≤ k - t * C.charge U := by
  rw [r.post.cold B y m]
  exact Cut.secant b (r.post.sound.block_good B m)

variable (A B : Cold P) (x : D.Draw A.slots) (y : D.Draw B.slots)

lemma Pair.peel (r : (x.peel A).Pair S V U) (m : y.box ⊆ (x.peel A).keep U) :
    S.wallet.cold A + V.wallet.cold B ≤ S.wallet.cold (A.prod B) := by
  have h : x.box ⊆ U.box := r.take
  have d : Disjoint x.box y.box := ((x.peel A).take_dis U).symm.mono_right m

  have f : (x.peel A).foyer U = U.τ := by simp [foyer,Draw.peel]
  have e : S.wallet.cold A = 1 * (x.peel A).charge U := by
    rw [r.pre.cold A x h,one_mul,charge,f]
    simp [tape,hold,Draw.peel,Stage.block,add_comm]
  have p : (x.pair y d).box ⊆ U.box := by rw [Draw.pair_box]; exact Finset.union_subset h (r.left m)
  rw [e, ← le_sub_iff_add_le', r.pre.cold (A.prod B) (x.pair y d) p]
  apply r.secant B y (r.right m)
  suffices z : (x.peel A).freeze.dil 1 + ((x.peel A).post U).block B y =
      U.block (A.prod B) (x.pair y d) by
    rw [f,z]
    exact (r.pre.sound.block_good (A.prod B) p).bid
  rw [Stage.block,Stage.block,Draw.film_pair,Draw.pair_box]
  have u : ((x.peel A).post U).base y.box = U.base (x.box ∪ y.box) := by
    have k : (U.box \ x.box) \ y.box = U.box \ (x.box ∪ y.box) := by ext; simp [and_assoc]
    simp [base,Cut.post,keep,Draw.peel,k]
  rw [u,add_left_comm]
  simp [Draw.peel]

end Cut

lemma Stage.State.peel (R : D.Ready) {S : D.Stage} (g : S.State) (A B : Cold P)
    (h : S.wallet.Has (A.prod B).slots) :
    ∃ V : D.Stage, V.State ∧ Receipt S.wallet A.slots V.wallet ∧
      S.wallet.cold A + V.wallet.cold B ≤ S.wallet.cold (A.prod B) := by
  rw [Block.slots_prod] at h
  obtain ⟨T,x,a⟩ := g.draft R h.left

  have d : (x.peel A).Deal S T x := ⟨a,rfl,x.peel_sound A a.sub⟩
  obtain ⟨_,y,o,m⟩ := d.side h
  exact ⟨_,d.state,d.receipt,(d.pair o).peel A B x y m⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Arm -/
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

def serial : P.W.Slot → ℕ
  | .key t => t.stamp.id
  | .aux _ => 0

def Stage.serial (T : D.Stage) := T.box.sup (fun x => Expedition.serial x.slot) + 1

lemma newer {T : D.Stage} {x} (m : x ∈ T.box) : serial x.slot < T.serial :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun x => serial x.slot) m)

variable {K I : Shape P.g}

def purse (K I : Shape P.g) := P.s.G * P.s.fee (K.prod I).vol

lemma purse_nn : 0 ≤ purse (P := P) K I := by
  exact mul_nonneg (Nat.cast_nonneg _) (P.s.ipc_fee_nn (K.prod I).vol_nonneg)

structure Arm (D : Expedition E P) (a : Bundle P.W (K.prod I)) where
  serial : ℕ
  x : D.Draw a.slots
  f : E.Seat D.machine.fuel
  p : E.Seat (D.machine.dummy I)

namespace Arm

variable {a : Bundle P.W (K.prod I)} (A : D.Arm a)

def stamp : P.Stamp where
  id := A.serial
  hero := true
  source := none
  rate := wr a
  err := we a + purse (P := P) K I
  nn := add_nonneg (we_nn _) purse_nn

def port : P.Port := ⟨K.prod I, A.stamp⟩

def src := A.x.beam a
def img := right A.src
def y := D.machine.T A.f I A.img
def z := D.machine.T A.f I A.p.sym
def out := zip (left A.src) A.y

def head : D.Tag (.key A.port) := ⟨A.out,D.y,0⟩

def m (D : Expedition E P) := D.machine.delay * (-1)

def cut : D.Cut where
  take := A.x.box
  give := {A.head.ticket}
  prop := {A.f.root, A.p.root}
  freeze := tap A.img + tap A.f.sym (m D) + tap A.p.sym 1 + tap A.z 1

@[simp] lemma tray_give (d) : tray A.cut.give d = tap A.out d := tray_singleton _ _

variable (T : D.Stage)

def dues (D : Expedition E P) (I : Shape P.g) := m D * E.rate D.machine.fuel + 2 * I.vol

def deck := T.foot + tap A.f.sym + tap A.p.sym

def spark := T.τ.H T.foot A.img

structure Loaded : Prop where
  R : D.Ready
  g : T.Sound
  sub : A.x.box ⊆ T.box
  fresh : ∀ x ∈ T.box, x.slot ≠ .key A.port
  dis : Disjoint T.τ.roots A.cut.prop
  ne : A.f.root ≠ A.p.root
  size : (K.prod I).vol ≤ P.s.H/4

namespace Loaded

variable {A T}

lemma load (R : D.Ready) (g : T.Sound) (x : D.Draw a.slots) (u : x.box ⊆ T.box)
    (s : (K.prod I).vol ≤ P.s.H/4) :
    ∃ A : D.Arm a, A.Loaded T ∧ A.x = x := by
  obtain ⟨f,j⟩ := Seat.exists_fresh D.machine.fuel T.τ.roots
  obtain ⟨p,k⟩ := Seat.exists_fresh (D.machine.dummy I) (insert f.root T.τ.roots)
  rw [Finset.mem_insert,not_or] at k

  refine ⟨⟨T.serial,x,f,p⟩,⟨R,g,u,?_,by simp [cut,j,k.2],Ne.symm k.1,s⟩,rfl⟩
  exact fun _ n e => (newer n).ne (congrArg Expedition.serial e)

variable (h : A.Loaded T)
include h

lemma type_src : D.machine.Typed _ A.src := A.x.typed_beam a h.R h.g.toSafe h.sub
lemma type_img : D.machine.Typed _ A.img := typed_right h.R h.type_src
lemma type_p : D.machine.Typed I A.p.sym := h.R.works.dummy_typed I _
lemma type_y : D.machine.Typed I A.y := h.R.works.translate _ _ _ h.type_img
lemma type_out : D.machine.Typed _ A.out := h.R.typed_zip (typed_left h.R h.type_src) h.type_y

lemma live_y (τ : E.Trace) : τ.Live (tap A.img + tap A.f.sym) A.y :=
  h.R.works.known _ _ _ h.type_img _
lemma live_z (τ : E.Trace) : τ.Live (tap A.p.sym + tap A.f.sym) A.z :=
  h.R.works.known _ _ _ h.type_p _

lemma props : rootsTest A.cut.prop 0 = tap A.f.root.sym + tap A.p.root.sym := by
  simp only [cut]
  rw [rootsTest_insert (by simpa using h.ne),rootsTest_singleton]

lemma feasible : A.cut.Feasible T where
  take := h.sub
  sep := by
    intro x k _ l
    cases Finset.mem_singleton.mp l
    exact h.fresh x k
  owned := by
    intro x k
    cases Finset.mem_singleton.mp k
    exact Port.not_native_of_source (t := A.port) rfl
  typed := by
    intro x k
    cases Finset.mem_singleton.mp k
    exact h.type_out

  sites := by
    rw [show sites A.cut.give = _ from sites_singleton A.head.ticket,Finset.singleton_subset_iff]
    exact A.cut.roots T h.g.y
  dis := h.dis
  ht := by simp [cut,h.ne,h.R.works.fuel_ht,h.R.works.dummy_ht]
  out := by
    rw [h.props,tray_give]
    suffices k : (A.cut.foyer T).Knows (A.cut.freeze + tap A.out)
        (tap A.src + (tap A.f.sym + tap A.p.sym)) from
      k.up (add_le_add (A.x.tray_to_beam a 0)
        (add_le_add (A.f.from_root _) (A.p.from_root _)))
    let B := tap A.src + (tap A.f.sym + tap A.p.sym)
    have s : (A.cut.foyer T).Live B A.src := .le Test.fst_le
    have l : (A.cut.foyer T).Live B A.f.sym := .le (by unfold B; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
    have r : (A.cut.foyer T).Live B A.p.sym := .le (by unfold B; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
    exact .add
      (.add (.add (.add (live_right s) (Live.tap l _)) (Live.tap r _))
        (Live.tap ((h.live_z _).trans (.add r l)) _))
      (live_zip (live_left s) ((h.live_y _).trans (.add (live_right s) l)))
  recover := by
    rw [h.props,tray_give]
    apply Knows.blind
    simp only [cut,Test.add_stamp,tap,Test.exact_stamp,tray_stamp]
    exact Test.both ((A.x.beam_to_tray a 0).trans (tap_zip
        (of_zip_left A.y Test.snd_le) (by change tap A.img ≤ _; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))))
      (Test.both ((A.f.to_root _).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) ((A.p.to_root _).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))))

lemma stable (π : E.Perm)
    (fix : ∀ x ∈ A.cut.take, x.sig ∘ π.act = x.sig)
    (e : Set.EqOn π.root id A.cut.prop) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
     (∀ x ∈ A.cut.give, x.sig ∘ π.act = x.sig) := by
  have f := A.f.perm_of_root π A.f (e (by simp [cut]))
  have fs : A.f.sym ∘ π.act = A.f.sym := congrArg Seat.sym f
  have ps : A.p.sym ∘ π.act = A.p.sym :=
    congrArg Seat.sym (A.p.perm_of_root π A.p (e (by simp [cut])))
  have s : A.src ∘ π.act = A.src :=
    Draw.read_pull (c := a.ctx) (fun i => fix _ (A.x.mem i))
  have i : A.img ∘ π.act = A.img := congrArg right s
  have j : A.y ∘ π.act = A.y := by rw [y,← h.R.works.symmetry π _ _ _ h.type_img,f,i]
  have k : A.z ∘ π.act = A.z := by rw [z,← h.R.works.symmetry π _ _ _ h.type_p,f,ps]
  constructor
  · simp [cut,tap,i,fs,ps,k]
  intro x m
  cases Finset.mem_singleton.mp m
  change zip (left (A.src ∘ π.act)) (A.y ∘ π.act) = _
  rw [s,j]; rfl

lemma reload {U} (g : U.Sound) (f : A.cut.Feasible U) : A.Loaded U where
  R := h.R
  g := g
  sub := f.take
  dis := f.dis
  ne := h.ne
  size := h.size
  fresh _ n := f.sep _ n A.head.ticket (Finset.mem_singleton_self _)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Press -/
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

variable {K I : Shape P.g}

lemma loss_nn (w : P.Wallet) (A : Cold P) (n : ℕ) : 0 ≤ w.loss A n := le_max_left ..

lemma fines_nn (w : P.Wallet) (a : Bundle P.W (K.prod I)) (img n) :
    0 ≤ w.fines a img n := by
  unfold fines
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (loss_nn ..) (we_nn a)) P.s.dust_nn)

structure Press (D : Expedition E P) (a : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) where
  x : D.Draw (.pi fun _ : Fin n => a.slots)
  serial : ℕ
   
  market : D.Stage

namespace Press
variable {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}
    (A : D.Press a img n)

def b := A.market.wallet.q.proj a
def score := A.market.wallet.cold (blueprint a img)
def full := A.market.wallet.cold ((blueprint a img).copies n)
def loss := A.market.wallet.loss (blueprint a img) n

def stamp : P.Stamp where
  id := A.serial
  hero := false
  source := none
  rate := if img then A.b else wr a - A.b
  err := A.market.wallet.fines a img n
  nn := fines_nn ..

def port : P.Port := ⟨if img then I else K, A.stamp⟩

def part (x : E.Ω → (K.prod I).Label) : (i : Bool) → (E.Ω → (if i then I else K).Label)
  | false => left x
  | true => right x

variable (i : Fin n)
def src := (A.x.nth i).beam a
def freeze : Exact E.Ω := if img then tap (A.src i) (-1) else tap (right (A.src i)) 1
def out := part (A.src i) img
def tile (d : ℝ := 0) := A.freeze i + tap (A.out i) d
def film := (A.x.nth i).film (blueprint a img)
def tag : D.Tag (.key A.port) := ⟨A.out i,D.y,i⟩
abbrev ticket := (A.tag i).ticket
abbrev one := A.stamp.one (if img then I else K)
def solo : D.Draw A.one.slots := .single (A.tag i)
lemma solo_beam : (A.solo i).beam A.one = A.out i := Draw.solo_beam (A.tag i)

def cut : D.Cut where
  take := A.x.box
  give := Finset.univ.image A.ticket
  prop := ∅
  freeze := ∑ i, A.freeze i

lemma inj : Function.Injective A.ticket :=
  fun _ _ e => Fin.ext (congrArg (fun x => x.tag.num) e)

lemma mem : A.ticket i ∈ A.cut.give :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma mem_iff {y} : y ∈ A.cut.give ↔ ∃ i, A.ticket i = y := by simp [cut]

lemma solo_sub : (A.solo i).box ⊆ A.cut.give := by
  change (Draw.single (A.tag i)).box ⊆ _
  simpa using A.mem i

lemma stock_give : stock A.cut.give (.key A.port) = n := by
  rw [stock, Finset.filter_true_of_mem (by
    intro t m; obtain ⟨j,rfl⟩ := A.mem_iff.mp m; rfl)]
  simp [cut, Finset.card_image_of_injective _ A.inj]

lemma freeze_tray : A.cut.freeze + tray A.cut.give = ∑ i, A.tile i := by
  simp only [cut,tray,Finset.sum_image A.inj.injOn,tile,Finset.sum_add_distrib]
  rfl

lemma fines : A.loss + 5 * we a + P.s.dust ≤ A.stamp.err := by
  change _ ≤ P.s.G * (A.loss + we a + P.s.dust)
  have a0 := show 0 ≤ A.loss from loss_nn ..
  have b0 := we_nn a
  have g := mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ P.s.G from
    (by norm_num : (5:ℝ) ≤ 1000000).trans P.s.ipc_large)
    (add_nonneg (add_nonneg a0 b0) P.s.dust_nn)
  linarith only [a0,b0,g,P.s.dust_nn]

lemma loss_nn : 0 ≤ A.loss := Expedition.loss_nn ..

variable (T : D.Stage)

lemma foyer : A.cut.foyer T = T.τ := by simp [Cut.foyer,cut]

lemma tape :
    A.cut.tape T = T.base A.x.box + ∑ i, A.tile i := by
  rw [Cut.tape,Cut.hold,add_left_comm,A.freeze_tray]
  rfl

abbrev post := A.cut.post T

lemma step : (A.post T).τ = T.τ.step A.cut.freeze (A.cut.hold T) := by
  rw [← A.foyer T]; rfl

def rest := A.x.panel (blueprint a img) T (Finset.univ.erase i)

structure Fit : Prop where
  model : A.market.Model T
  sub : A.x.box ⊆ T.box
  fresh : ∀ y ∈ T.box, y.slot ≠ .key A.port
  nh : a.l.All fun t => t.stamp.hero = false
  size : (K.prod I).vol ≤ P.s.M
  hn : 2 ≤ n

end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Tile -/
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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable (A : D.Press a img n) (i : Fin n)

lemma film_eq :
    A.film i = tray (A.x.nth i).box (if img then -1 else 0) +
      tap (right (A.src i)) (if img then 0 else 1) := by
  rw [film,Draw.film_cold]
  congr 1
  · exact (A.x.nth i).starts_const _

lemma tile_le (d : ℝ) :
    A.tile i d ≤ tap (A.src i) (if img then -1 else d) +
      tap (right (A.src i)) (if img then d else 1) := by
  cases img
  · exact Test.both Test.snd_le (tap_left Test.fst_le)
  · exact le_rfl

lemma read : A.tile i ≤ A.film i := by
  rw [film_eq]
  exact (A.tile_le i 0).trans (add_le_add ((A.x.nth i).tray_to_beam a _) le_rfl)

lemma write : A.film i ≤ A.tile i := by
  rw [film_eq]
  refine le_trans (add_le_add ((A.x.nth i).beam_to_tray a _) le_rfl) ?_
  cases img
  · exact Test.both (tap_zip Test.snd_le ((Test.exact_mono (by norm_num : (0:ℝ) ≤ 1)).trans Test.fst_le))
      Test.fst_le
  · exact le_rfl

lemma tile_stamp (d : ℝ) : (A.tile i d).stamp 0 ≤ tray (A.x.nth i).box := by
  have e : (A.tile i d).stamp 0 = (A.tile i).stamp 0 := by simp [tile]
  rw [e]
  exact (Test.stamp_mono 0 (A.read i)).trans (Draw.film_stamp_le ..)

lemma tray_le : tray (A.x.nth i).box ≤ (A.tile i).stamp 0 := by
  refine le_trans ?_ (Test.stamp_mono 0 (A.write i))
  rw [film_eq,Test.add_stamp,tray_stamp]; exact Test.fst_le

namespace Fit

variable {A} {T : D.Stage} (h : A.Fit T)
include h

lemma R : D.Ready := h.model.ready
lemma g : T.Sound := h.model.sound

lemma ith (j) : (A.x.nth j).box ⊆ T.box := (A.x.nth_sub _).trans h.sub
lemma type_src (j) : D.machine.Typed _ (A.src j) :=
  (A.x.nth j).typed_beam a h.R h.g.toSafe (h.ith j)
lemma type_out (j) : D.machine.Typed _ (A.out j) := by
  cases img
  · exact typed_left h.R (h.type_src j)
  · exact typed_right h.R (h.type_src j)

lemma feasible : A.cut.Feasible T where
  take := h.sub
  sep y m _ q := by
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q; exact h.fresh y m
  owned _ q := by
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q; exact Port.not_native_of_source (t := A.port) rfl
  typed _ q := by
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q; exact h.type_out _
  sites := by
    rw [foyer]; intro r m
    obtain ⟨_,q,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q
    exact h.g.y
  dis := by simp [cut]
  ht := by simp [cut]
  out := by
    rw [freeze_tray]
    apply Knows.blind
    simp only [cut,rootsTest_empty,add_zero,Test.sum_stamp,tray_stamp]
    rw [← A.x.all_boxes,A.x.tray_boxes]
    exact Finset.sum_le_sum fun _ _ => A.tile_stamp _ _
  recover := by
    rw [freeze_tray]
    apply Knows.blind
    simp only [cut,rootsTest_empty,add_zero,Test.sum_stamp,tray_stamp]
    rw [← A.x.all_boxes,A.x.tray_boxes]
    exact Finset.sum_le_sum fun _ _ => A.tray_le _

lemma safe : (A.post T).Safe := h.feasible.safe h.g.toSafe
lemma ready : T.τ.Ready A.cut.freeze (A.cut.hold T) := by
  rw [← A.foyer T]
  exact h.feasible.ready h.g.toSafe

lemma charge : T.τ.charge A.cut.freeze (A.cut.hold T) = A.full := by
  have p := A.x.panel_model (blueprint a img) h.model h.sub Finset.univ n (by simp)
  rw [Trace.charge,Cut.order_eq,full,← p.2]
  have g := h.ready.order
  rw [Cut.order_eq] at g
  apply le_antisymm
  · refine (p.1.bid.down ?_).cold g
    rw [tape,Draw.panel,A.x.all_boxes]
    exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => A.read _)
  · refine (g.bid.down ?_).cold p.1
    rw [tape,Draw.panel,A.x.all_boxes]
    exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => A.write _)

lemma rest_good (j) : T.τ.Good (A.rest j T) :=
  (A.x.panel_model (blueprint a img) h.model h.sub (Finset.univ.erase j) _ rfl).1

lemma rest_price (j) : T.τ.p (A.rest j T) ≤ A.full - A.score + A.loss :=
  A.x.panel_erase (blueprint a img) h.model h.sub h.hn (by simp) j

lemma refit {U} (m : A.market.Model U) (k : A.cut.Feasible U) : A.Fit U where
  model := m
  sub := k.take
  fresh y a := k.sep y a _ (A.mem ⟨0, by have := h.hn; omega⟩)
  nh := h.nh
  size := h.size
  hn := h.hn

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Temper -/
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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

lemma kernel_score (A : D.Press a false n) : A.score = A.b := rfl

variable {A : D.Press a img n} {T : D.Stage}

lemma other_tile {i j} (ne : j ≠ i) :
    A.tile j ≤ A.x.batch (blueprint a img) (Finset.univ.erase i) :=
  (A.read j).trans (A.x.in_batch (blueprint a img) (i := j) (by simp [ne]))

lemma moving {X : Exact E.Ω} {i : Fin n} {d : ℝ}
    (b : T.base A.x.box ≤ X) (thisTile : A.tile i d ≤ X)
    (others : ∀ j, j ≠ i → A.tile j ≤ X) :
    A.cut.freeze + (A.post T).slide (A.ticket i) d ≤ X := by
  refine Test.both ?_ (Test.both (Test.both ((T.y_base _).trans b) ?_) (Test.snd_le.trans thisTile))
  · change (∑ j, A.freeze j) ≤ X
    refine Test.sum_le.mpr (fun j _ => ?_)
    by_cases n : j = i
    · subst j; exact Test.fst_le.trans thisTile
    exact Test.fst_le.trans (others j n)
  refine Test.sum_le.mpr fun x m => ?_
  obtain ⟨m,r⟩ := Finset.mem_sdiff.mp m
  rcases Finset.mem_union.mp m with m|m
  · exact (in_tray m _).trans (Test.snd_le.trans b)
  obtain ⟨j,rfl⟩ := A.mem_iff.mp m
  exact Test.snd_le.trans (others j (by rintro rfl; simp at r))

namespace Fit

lemma proj (h : A.Fit T) (i) : T.τ.H T.foot (right (A.src i)) = A.b :=
  (h.model.proj a (A.x.nth i) (h.ith i)).symm

lemma image_score {B : D.Press a true n} (h : B.Fit T) (i : Fin n) :
    B.b ≤ B.score + (wr a + we a) := by
  rw [← h.proj i, score, h.model.cold _ _ (h.ith i)]
  refine ((B.x.nth i).light_lower a h.g (h.ith i)).trans (add_le_add ?_ le_rfl)
  refine ((h.g.toSafe.block_good _ (h.ith i)).bid.down ?_).cold
    ((B.x.nth i).light_good a h.g.toSafe (h.ith i) _ _)
  rw [Stage.block,add_assoc]
  exact add_le_add le_rfl (B.read i)

lemma pulse (h : A.Fit T) (i) {d} (n : |d| ≤ 1) :
    T.τ.Bid none (T.base (A.x.nth i).box + A.tile i d)
      (A.score + d * A.stamp.rate + 2 * we a) := by
  have r : |if img then (-1 : ℝ) else d| ≤ 1 := by split; norm_num; exact n
  have q : (if img then -1 else d) ≤ (if img then d else 1) := by
    split
    · exact (abs_le.mp n).1
    · exact (abs_le.mp n).2
  refine ((((A.x.nth i).light_good a h.g.toSafe (h.ith i) _ _).bid.mono
    ((A.x.nth i).light a h.g (h.ith i) r q)).down
      (by rw [add_assoc]; exact add_le_add le_rfl (A.tile_le i d))).mono ?_
  erw [h.proj i]
  cases img
  · rw [kernel_score]
    simp [stamp]
    linarith only [we_nn a]
  · simp [stamp]
    linarith only [h.image_score i]

lemma linear (h : A.Fit T) (i) : (A.post T).Linear (A.ticket i) := by
  intro d n
  have g := h.safe.slide (A.cut.mint T (A.mem i)) d
  have b := A.x.bid_erase (blueprint a img) h.model h.sub i (h.pulse i n) (A.tile_stamp i d)
  have b := b.mono (add_le_add (h.rest_price i) le_rfl)
  rw [A.step T] at g ⊢
  refine ((b.down ?_).peel_cold (s := 1) g).trans ?_
  · rw [Test.dil_one]
    exact moving Test.fst_le (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
      (fun _ n => (other_tile n).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
  rw [h.charge]
  change _ ≤ d * A.stamp.rate + A.stamp.err
  linarith only [A.fines,we_nn a,P.s.dust_nn]

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Wedge -/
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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable {T : D.Stage}

lemma live_src {A : D.Press a img n} (h : A.Fit T) (i : Fin n) :
    T.τ.Live T.foot (A.src i) :=
  (A.x.nth i).live_beam a (h.ith i)

lemma live_out (A : D.Press a img n) (T : D.Stage) (i : Fin n) :
    (A.post T).τ.Live (A.post T).foot (A.out i) :=
  .le ((A.post T).in_foot (A.cut.mint T (A.mem i)))

open Stage
namespace Fit

lemma burn_peel {A : D.Press a img n} (h : A.Fit T)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots)
    {F : Type} {z : E.Ω → F}
    (l : ((A.post T).Fueled f).Live ((A.post T).burner f) z)
    {p : ℝ} (b : (T.Fueled f).Bid none (A.cut.tape T + tap f.sym + tap z 1) p) :
    ((A.post T).Fueled f).H ((A.post T).burner f) z ≤ p - A.full := by
  have m' : f.root ∉ (A.post T).τ.roots := by rwa [A.step,roots_step]
  have d := Finset.disjoint_singleton_right.mpr m
  have e : _ = (A.post T).Fueled f := (h.ready.step_enlarge (f.good 0) d).trans
    (by rw [Fueled,A.step])
  have g := (h.safe.burn m').tap l 1
  rw [H,burner_stamp]
  rw [← e] at g ⊢

  refine ((b.down ?_).peel_cold (s := 1) g).trans ?_
  · rw [Test.dil_one,burner,h.feasible.foot,Cut.tape]
    exact le_of_eq (by ac_rfl)
  · rw [Fueled,h.ready.charge_enlarge (f.good 0) d,h.charge,one_mul]

variable {A : D.Press a false n} (h : A.Fit T)
include h

lemma foot_le_rest (i) : T.foot ≤ A.rest i T := by
  unfold rest Draw.panel
  rw [← T.restore ((A.x.boxes_sub (Finset.univ.erase i)).trans h.sub),A.x.tray_boxes]
  refine add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_))
  change _ ≤ A.film j
  rw [film_eq]; exact Test.fst_le

lemma coverage (i) : A.cut.tape T ≤ A.rest i T + tap (right (A.src i)) 1 := by
  rw [tape]
  refine Test.both (((T.base_le _).trans (h.foot_le_rest i)).trans Test.fst_le)
    (Test.sum_le.mpr fun j _ => ?_)
  by_cases n : j = i
  · subst j
    exact Test.both Test.snd_le
      (tap_left ((((A.x.nth i).at_zero a (h.ith i)).trans (h.foot_le_rest i)).trans Test.fst_le))
  exact ((other_tile n).trans Test.snd_le).trans Test.fst_le

lemma read_gap {i j} (ne : i ≠ j) {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    (T.Fueled f).Bid none
      (A.rest i T + tap f.sym + tap (A.src i - D.machine.T f _ (A.src j)) 1)
      (T.τ.p (A.rest i T) + (wr a + we a)) := by
  have b := (f.add_good (h.rest_good i) m 0).bid
  rw [f.add_p (h.rest_good i) m,zero_mul,add_zero] at b
  refine (b.addH ?_ (h.g.toSafe.burn m)
    (burn_live h.R (h.type_src j) (live_src h i) (live_src h j)) ?_).mono
    (add_le_add le_rfl (h.g.bundle a h.nh h.R _ _ (h.ith i) (h.ith j) (A.x.nth_dis ne) m))
  · apply Knows.blind
    simpa [burner,rest] using add_le_add
      (A.x.panel_stamp (blueprint a false) h.sub (Finset.univ.erase i))
      (le_refl (tap f.sym))
  · rw [burner_stamp]
    simpa [burner] using add_le_add (h.foot_le_rest i) (le_refl (tap f.sym))

lemma recover {i j} (ne : i ≠ j) {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    (T.Fueled f).Bid none
      (A.cut.tape T + tap f.sym + tap (A.out i - D.machine.T f _ (A.out j)) 1)
      (T.τ.p (A.rest i T) + (wr a + we a) + P.s.dust) := by
  have v : I.vol ≤ P.s.H := by
    have z := h.size
    rw [Shape.vol_prod] at z
    have b : (P.s.T:ℝ) ≤ P.s.H := by simpa using P.s.T_pow_le_H (by decide : 1 ≤ 1000000)
    exact (le_add_of_nonneg_left K.vol_nonneg).trans (z.trans (P.s.M_T.trans b))
  have F := (h.R.T_right f (h.type_src j)).symm.tap
    (h.R.forward I v f _ (typed_right h.R (h.type_src j)) 1 0 (T.Fueled f))
  simp at F
  have Y : tap (right (A.src j)) 1 ≤ A.rest i T :=
    Test.fst_le.trans ((other_tile (A := A) ne.symm).trans Test.snd_le)
  have b := (h.read_gap ne m).use F ((add_le_add Y le_rfl).trans Test.fst_le)
  have b := b.free (((Mist.refl (left (A.src i))).sub
    (h.R.T_left f (h.type_src j))).may _ 1) (tap_left (a := A.src i - D.machine.T f _ (A.src j)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
  refine b.down (Test.both (Test.both ((h.coverage i).trans ?_) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) Test.snd_le)
  exact Test.both (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
    (Test.tap_of_sub _ (tap_right (a := A.src i - D.machine.T f _ (A.src j)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (Test.snd_le.trans Test.fst_le))

lemma kernel_abs {i j} (ne : i ≠ j) : (A.post T).Absorbs (A.tag i) (A.tag j) := by
  intro f m'
  have m : f.root ∉ T.τ.roots := by rwa [A.step,roots_step] at m'
  refine (h.burn_peel m (burn_live h.R (h.type_out j) (A.live_out T i) (A.live_out T j))
    (h.recover ne m)).trans ?_
  change _ ≤ wr a - A.b + A.stamp.err
  have p := h.rest_price i; rw [kernel_score] at p
  linarith only [p,A.fines,we_nn a,P.s.dust_nn]

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Carousel -/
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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable (A : D.Press a img n)

lemma rotate (f : Equiv.Perm (Fin n)) (π : E.Perm)
    (r : ∀ i j, (A.x.nth i).sig j ∘ π.act = (A.x.nth (f i)).sig j) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
      ∀ i, A.out i ∘ π.act = A.out (f i) := by
  have h (i) : A.src i ∘ π.act = A.src (f i) :=
    Draw.read_pull (c := a.ctx) (r i)
  constructor
  · simp only [cut,Test.sum_pull]
    refine Fintype.sum_equiv f _ _ fun i => ?_
    cases img
    · exact congrArg (fun x => tap (right x) 1) (h i)
    · exact congrArg (tap · (-1)) (h i)
  intro i; cases img
  · exact congrArg left (h i)
  · exact congrArg right (h i)

lemma stable (π : E.Perm) (fix : ∀ x ∈ A.cut.take, x.sig ∘ π.act = x.sig) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
      ∀ x ∈ A.cut.give, x.sig ∘ π.act = x.sig := by
  obtain ⟨l,r⟩ := A.rotate 1 π (fun i j => fix _ (A.x.mem ⟨i,j⟩))
  refine ⟨l, fun _ m => ?_⟩
  obtain ⟨i,rfl⟩ := A.mem_iff.mp m; exact r i

variable {A} {T : D.Stage}

lemma Fit.swap (h : A.Fit T) (i j : Fin n) :
    ∃ π, (A.post T).Switch (A.tag i) (A.tag j) π := by
  let f := Equiv.swap i j
  obtain ⟨π,u⟩ := h.g.symm.draw h.sub
    (show (A.x.slice f.toEmbedding).box ⊆ _ from (A.x.perm_box f).symm ▸ h.sub)
  obtain ⟨l,r⟩ := A.rotate f π (fun i k => u.sig ⟨i,k⟩)
  refine ⟨π,Cut.motion u.toMotion (π.push_fixed (by simp [cut])) l,?_,?_,?_⟩
  · have e := r i
    rw [show f i = j from Equiv.swap_apply_left _ _] at e; exact e
  · have e := r j
    rw [show f j = i from Equiv.swap_apply_right _ _] at e; exact e
  intro x m p q
  rcases Finset.mem_union.mp m with v|v
  · obtain ⟨v,w⟩ := Finset.mem_sdiff.mp v
    exact u.fixed x v w (by rw [A.x.perm_box]; exact w)
  obtain ⟨k,rfl⟩ := A.mem_iff.mp v
  have e := r k
  rw [show f k = k from Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact p rfl) (by rintro rfl; exact q rfl)] at e
  exact e

end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Flash -/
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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable {T : D.Stage} {A : D.Press a true n}

open Stage
namespace Fit

lemma cable (h : A.Fit T) (i : Fin n)
    (y : D.Draw a.slots) (my : y.box ⊆ T.box)
    (d : Disjoint (A.x.nth i).box y.box)
    (l : (A.post T).τ.Live (A.post T).foot (right (y.beam a)))
    {f : E.Seat D.machine.fuel} (m : f.root ∉ (A.post T).τ.roots) :
    (A.post T).wireAt f (right (y.beam a)) (A.out i) ≤ A.stamp.rate + A.stamp.err := by
  have ty := typed_right h.R (y.typed_beam a h.R h.g.toSafe my)
  refine (h.feasible.burn h.g.toSafe m
    (burn_live h.R ty (live_right (live_src h i)) (live_right (y.live_beam a my)))
    (burn_live h.R ty (A.live_out T i) l)).trans ?_
  refine (h.g.image a h.nh h.R _ y (h.ith i) my d (fun p => m (A.cut.roots T p))).trans ?_
  erw [h.proj i]
  refine add_le_add le_rfl ?_
  linarith only [A.loss_nn,A.fines,we_nn a,P.s.dust_nn]

lemma image_abs (h : A.Fit T) {i j} (n : i ≠ j) :
    (A.post T).Absorbs (A.tag i) (A.tag j) :=
  fun _ m => h.cable i (A.x.nth j) (h.ith j) (A.x.nth_dis n) (A.live_out T j) m

lemma sound {B : D.Press a img n} (h : B.Fit T) : B.cut.Sound T where
  toFeasible := h.feasible
  linear x m := by
    obtain ⟨i,rfl⟩ := B.mem_iff.mp m; exact h.linear i
  absorb := by
    intro t _ x y mx my n
    obtain ⟨i,e⟩ := B.mem_iff.mp mx
    have z : B.port = t := by
      have k : (Catalog.Slot.key B.port : P.W.Slot) = .key t := congrArg Ticket.slot e
      injection k
    subst t
    obtain ⟨j,f⟩ := B.mem_iff.mp my
    cases Tag.ticket_injective e
    cases Tag.ticket_injective f
    have r : i ≠ j := by rintro rfl; exact n rfl
    cases img
    · exact h.kernel_abs r
    · exact h.image_abs r
  stable π f _ := B.stable π f
  swaps := by
    intro s x y mx my _
    obtain ⟨i,e⟩ := B.mem_iff.mp mx
    have z : (Catalog.Slot.key B.port : P.W.Slot) = s := congrArg Ticket.slot e
    subst s
    obtain ⟨j,f⟩ := B.mem_iff.mp my
    cases Tag.ticket_injective e
    cases Tag.ticket_injective f
    exact h.swap i j

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Together -/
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

lemma Cut.Feasible.pass {T : D.Stage} {C : D.Cut} (h : C.Feasible T) (g : T.Safe)
    {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x)
    (r : (C.post T).τ.Live (C.post T).foot x) :
    (C.post T).τ.H (C.post T).foot x ≤ T.τ.H T.foot x := by
  rw [H,H,Stage.foot_stamp,Stage.foot_stamp]
  refine h.through g (g.good.tap l 1) ((h.safe g).good.tap r 1)
    (((tray_mono h.take _).trans Test.snd_le).trans Test.fst_le) ?_
  rw [h.foot,add_right_comm T.foot]
  exact add_le_add (add_le_add (T.base_le _) le_rfl) le_rfl

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

lemma Fit.pub {A : D.Press a false n} {T : D.Stage} (h : A.Fit T) (i) :
    (A.post T).τ.Live 0 (right (A.src i)) := by
  rw [A.step]
  have k : A.freeze i ≤ A.cut.freeze := by
    change _ ≤ ∑ i, A.freeze i
    apply Test.le_sum (Finset.mem_univ i)
  exact h.ready.publish k zero_lt_one

lemma public_add {F : Type} [AddCommGroup F] {x y : E.Ω → F}
    {τ : E.Trace} {G : Exact E.Ω}
    (g : τ.Good G) (l : τ.Live G x) (p : τ.Live 0 y) :
    τ.H G (x+y) ≤ τ.H G x := by
  have b := (g.H_bid l).free (Live.at_depth p 1) (by simp)
  refine (b.down ?_).boundH g (Live.map₂ l (p.up Test.nonneg) (· + ·))
  exact Test.both (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (Test.tap_add (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))

open Stage

structure Together (A : D.Press a img n) (V T : D.Stage) (y : D.Draw a.slots) : Prop where
  fit : A.Fit T
  post : V.Model (A.post T)
  rem : y.box ⊆ A.cut.keep T

namespace Together

variable {V T : D.Stage} {y : D.Draw a.slots}
section
variable {A : D.Press a img n} (h : A.Together V T y)
include h

lemma pre : y.box ⊆ T.box := h.rem.trans (A.cut.sub T)
lemma sub : y.box ⊆ (A.post T).box := h.rem.trans (A.cut.save T)
lemma dis (i) : Disjoint (A.x.nth i).box y.box :=
  (A.cut.take_dis T).symm.mono (A.x.nth_sub _) h.rem
lemma apart (i) : Disjoint (A.solo i).box y.box :=
  h.fit.feasible.give_dis.symm.mono (A.solo_sub _) h.rem

lemma two : ∃ i j : Fin n, i ≠ j := by
  have := h.fit.hn
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

end

lemma kernel {A : D.Press a false n} (h : A.Together V T y) :
    V.wallet.q.minusK a A.one ≤ wr a + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,j,n⟩ := h.two
  rw [h.post.minusK a A.one y (A.solo i) h.sub
    ((A.solo_sub i).trans (A.cut.mint T)) (h.apart i).symm]
  erw [A.solo_beam i]
  have e (x : E.Ω → (K.prod I).Label) : x - zip (α := K) (A.out i) (0 : E.Ω → I.Label) =
      (x - A.src i) + zip (0 : E.Ω → K.Label) (right (A.src i)) := by
    ext <;> simp [out,part,zip,left,right]
  rw [e]
  have s := h.fit.pub i
  have l : (A.post T).τ.Live (A.post T).foot (y.beam a - A.src i) :=
    Live.map₂ (y.live_beam a h.sub) (live_zip (α := K) (A.live_out T i) (s.up Test.nonneg)) (· - ·)
  refine (public_add (y := zip (0 : E.Ω → K.Label) (right (A.src i))) h.fit.safe.good l
    (live_zip (.le tap_zero) s)).trans
    ((h.fit.feasible.pass (x := y.beam a - A.src i) h.fit.g.toSafe
      (Live.map₂ (y.live_beam a h.pre) (live_src h.fit i) (· - ·)) l).trans ?_)
  refine (h.fit.g.bundle_diag a h.fit.nh h.fit.R h.fit.size y (A.x.nth i) (A.x.nth j) h.pre (h.fit.ith i)
    (h.fit.ith j) (h.dis j).symm (A.x.nth_dis n)).trans ?_
  linarith only [A.fines,A.loss_nn,we_nn a,P.s.dust_nn,
    P.s.ipc_fee_small (K.prod I).vol_nonneg,P.s.ipc_fee_nn (K.prod I).vol_nonneg]

variable {A : D.Press a true n}

lemma image (h : A.Together V T y) :
    V.wallet.q.minusI A.one a ≤ A.stamp.rate + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,j,n⟩ := h.two
  rw [h.post.minusI A.one a (A.solo i) y
    ((A.solo_sub i).trans (A.cut.mint T)) h.sub (h.apart i)]
  erw [A.solo_beam i]
  refine (h.fit.feasible.pass h.fit.g.toSafe
    (Live.map₂ (live_right (live_src h.fit i)) (live_right (y.live_beam a h.pre)) (· - ·))
    (Live.map₂ (g := right (y.beam a)) (f := right (A.src i)) (A.live_out T i)
      (live_right (y.live_beam a h.sub)) (· - ·))).trans ?_
  refine (h.fit.g.shadow a h.fit.nh h.fit.R h.fit.size _ y _
    (h.fit.ith i) h.pre (h.fit.ith j) (A.x.nth_dis n) (h.dis j).symm (h.dis i)).trans ?_
  erw [h.fit.proj i]
  rw [show A.stamp.rate = A.b from rfl]
  linarith only [A.fines,A.loss_nn,we_nn a,P.s.dust_nn,
    P.s.ipc_fee_small (K.prod I).vol_nonneg,P.s.ipc_fee_nn (K.prod I).vol_nonneg]

lemma wire (h : A.Together V T y) :
    V.wallet.wire a A.one ≤ A.stamp.rate + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,_⟩ := h.two
  rw [h.post.wire_two a A.one y (A.solo i) h.sub
    ((A.solo_sub i).trans (A.cut.mint T)) (h.apart i).symm (A.post T).fuel_fresh]
  erw [A.solo_beam i]
  exact (h.fit.cable i y h.pre (h.dis i) (live_right (y.live_beam a h.sub))
    (A.post T).fuel_fresh).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (P.s.ipc_fee_nn (K.prod I).vol_nonneg)))

end Together
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Produce -/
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

variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}
    {A : D.Press a img n} {S T : D.Stage}

lemma Press.Fit.produce (h : A.Fit T) (d : A.market.Draft T A.x)
    (has : A.market.wallet.Has ((SlotList.pi fun _ : Fin n => a.slots).prod a.slots)) :
    (A.post T).State ∧ Production A.market.wallet a img n (A.post T).wallet A.stamp := by
  have e : A.cut.Deal A.market T A.x := ⟨d,rfl,h.sound⟩
  obtain ⟨U,y,o,r⟩ := e.side has
  have p := e.pair o
  have z : A.Together (A.post T) U y :=
    ⟨h.refit p.pre p.toFeasible,p.post,r⟩
  refine ⟨e.state,e.receipt.toMove,
    e.mint A.port false n (by have := h.hn; omega) rfl rfl A.stock_give.ge,
    rfl,le_rfl,?_,?_,?_⟩
  · rintro rfl
    exact z.kernel
  · rintro rfl
    exact z.image
  · rintro rfl
    exact z.wire

lemma Stage.State.produce (R : D.Ready) (g : S.State)
    (a : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) (hn : 2 ≤ n)
    (size : (K.prod I).vol ≤ P.s.M)
    (nh : a.l.All fun t => t.stamp.hero = false)
    (has : S.wallet.Has ((blueprint a img).copies (n+2)).slots) :
    ∃ V : D.Stage, ∃ s, V.State ∧ Production S.wallet a img n V.wallet s := by
  have use : S.wallet.Has ((SlotList.pi fun _ : Fin n => a.slots).prod a.slots) := by
    intro k hk
    refine le_trans ?_ (has k hk)
    change _ ≤ needs (.pi fun _ : Fin (n+2) => a.slots) k
    simp [needs_prod,needs_pi,add_mul]; omega
  obtain ⟨T,x,d⟩ := g.draft R use.left
  let A : D.Press a img n := ⟨x,T.serial,S⟩
  have h : A.Fit T := ⟨d.toModel,d.sub,
    fun _ m e => (newer m).ne (congrArg Expedition.serial e),nh,size,hn⟩
  exact ⟨A.post T,A.stamp,h.produce d use⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Deck -/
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

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

omit h in
lemma foyer (A : D.Arm a) (T : D.Stage) :
    A.cut.foyer T = (T.τ.enlarge {A.f.root}).enlarge {A.p.root} := by
  rw [Cut.foyer,← enlarge_union,Finset.singleton_union]; rfl

lemma small : I.vol ≤ P.s.H := by
  have i := h.size
  rw [Shape.vol_prod] at i
  linarith only [i,K.vol_nonneg,I.vol_nonneg]

lemma fuel : A.f.root ∉ T.τ.roots := Finset.disjoint_right.mp h.dis (by simp [cut])
lemma pad : A.p.root ∉ T.τ.roots := Finset.disjoint_right.mp h.dis (by simp [cut])

lemma second : A.p.root ∉ (T.τ.enlarge {A.f.root}).roots := by simp [h.pad,h.ne.symm]
lemma first : A.f.root ∉ (T.τ.enlarge {A.p.root}).roots := by simp [h.fuel,h.ne]

lemma prep {G} (g : T.τ.Good G) (d e) :
    (A.cut.foyer T).Good (G + tap A.f.sym d + tap A.p.sym e) := by
  rw [foyer]; exact A.p.add_good (A.f.add_good g h.fuel d) h.second e

lemma boot {G} (g : T.τ.Good G) (d e) :
    (A.cut.foyer T).Bid none (G + tap A.f.sym d + tap A.p.sym e)
      (T.τ.p G + d * E.rate D.machine.fuel + e * I.vol) := by
  have b := (h.prep g d e).bid
  rw [foyer,A.p.add_p (A.f.add_good g h.fuel d) h.second,A.f.add_p g h.fuel,
    h.R.works.dummy_rate,← foyer] at b
  exact b

lemma boot_zero (d e) :
    (A.cut.foyer T).Bid none (T.foot + tap A.f.sym d + tap A.p.sym e)
      (d * E.rate D.machine.fuel + e * I.vol) := by
  have z := h.g.good.zero
  rw [T.foot_stamp] at z
  simpa [z] using h.boot h.g.good d e

lemma bootW {G} (g : T.τ.Good G) (v d e) :
    (A.cut.foyer T).Bid v (widen (G + tap A.f.sym d + tap A.p.sym e))
      (T.τ.q v (widen G) + d * E.rate D.machine.fuel + e * I.vol) := by
  have b := (h.prep g d e).bidW v
  have g' := (A.f.add_good g h.fuel d).valid v
  simp [tap] at g' b ⊢
  rw [foyer,A.p.add_q g' h.second,A.f.add_q (g.valid v) h.fuel,
    h.R.works.dummy_rate,← foyer] at b
  exact b

lemma good : (A.cut.foyer T).Good (A.deck T) := h.prep h.g.good 0 0

omit h in
@[simp] lemma deck_stamp : (A.deck T).stamp 0 = A.deck T := by simp [deck]

lemma promote {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x) :
    (A.cut.foyer T).Live (A.deck T) x :=
  (l.persist (A.cut.extends_pre T)).up (Test.fst_le.trans Test.fst_le)

lemma H {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x) :
    (A.cut.foyer T).H (A.deck T) x = T.τ.H T.foot x := by

  rw [foyer,deck,(A.f.add_good h.g.good h.fuel 0).H_left (A.p.good 0) (by simpa using h.second)
    (Live.enlarge_left l _ _)]
  exact h.g.good.H_left (A.f.good 0) (by simpa using h.fuel) l

lemma H_burn {F : Type} {x : E.Ω → F} (l : (T.Fueled A.f).Live (T.burner A.f) x) :
    (A.cut.foyer T).H (A.deck T) x = (T.Fueled A.f).H (T.burner A.f) x := by
  rw [foyer]; exact (A.f.add_good h.g.good h.fuel 0).H_left (A.p.good 0)
    (by simpa using h.second) l

lemma src : tap A.src ≤ T.foot := A.x.at_zero a h.sub

lemma img : tap A.img ≤ T.foot := tap_right h.src

lemma y : (A.cut.foyer T).Live (A.deck T) A.y :=
  (h.live_y _).trans (.add (h.promote (.le h.img)) (.le (Test.snd_le.trans Test.fst_le)))

lemma z : (A.cut.foyer T).Live (A.deck T) A.z :=
  (h.live_z _).up (by unfold deck; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

lemma spark : T.τ.p (T.foot + tap A.img 1) = A.spark T := by
  simp [Trace.H, Arm.spark]

lemma fire (d) : T.τ.Good (T.foot + tap A.img d) :=
  h.g.good.tap (.le h.img) d

lemma foot {d Y} (m : T.base A.x.box ≤ Y) (i : tap A.img ≤ Y) (o : tap A.out d ≤ Y)
    (p : 0 ≤ d) : T.foot ≤ Y :=
  (A.x.reset a h.sub).trans (Test.both m (tap_zip (Test.subtap (tap_left (a := A.out) o) p) i))

omit h in
lemma tape (A : D.Arm a) (T : D.Stage) :
    A.cut.tape T = tap A.img + tap A.f.sym (m D) + tap A.p.sym 1 + tap A.z 1 +
      (T.base A.x.box + tap A.out) := by
  rw [Cut.tape,Cut.hold,tray_give]; rfl

lemma do_tape {Y}
    (t : T.foot ≤ Y) (f : tap A.f.sym (m D) ≤ Y)
    (p : tap A.p.sym 1 ≤ Y) (y : tap A.y ≤ Y) (z : tap A.z 1 ≤ Y) :
    A.cut.tape T ≤ Y := by
  rw [tape]
  exact Test.both (Test.both (Test.both (Test.both (h.img.trans t) f) p) z)
    (Test.both ((T.base_le _).trans t) (tap_zip (tap_left (h.src.trans t)) y))

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Floor -/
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

lemma Ready.T_zip {α β : Shape P.g} {x y} (R : D.Ready)
    (hx : D.machine.Typed α x) (hy : D.machine.Typed β y) (f) :
    Mist (D.machine.T f (α.prod β) (zip x y))
      (zip (D.machine.T f α x) (D.machine.T f β y)) := by
  intro τ d
  have g := R.typed_zip hx hy
  have b := ((R.T_left f g).symm τ d).add ((R.T_right f g).symm τ d)
  rw [add_zero] at b
  have u := b.down (tap_zip Test.fst_le Test.snd_le)
  exact u

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

private lemma recoup :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (m D) + tap A.y + tap A.p.sym + tap A.z)
      (A.cut.charge T - I.vol + P.s.dust) := by
  let B d s := T.foot + tap A.f.sym d + tap A.y + tap A.p.sym s + tap A.z s
  have l : (A.cut.foyer T).Bid none (B (m D) 1) (A.cut.charge T) := by
    refine ((h.feasible.good h.g.toSafe).bid).down ?_
    rw [tape]
    exact Test.both (Test.both (Test.both (Test.both
      (h.foot (d := 0) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) le_rfl) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
      (of_zip_right (left A.src) (by change tap A.out ≤ _; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

  have r : (A.cut.foyer T).Bid none (B 0 (-1)) (-I.vol + P.s.dust) := by
    have j := h.R.forward I h.small A.f _ h.type_p (-1) 0 (A.cut.foyer T)

    rw [add_zero,mul_zero,abs_neg,abs_one,abs_zero,add_zero,one_mul] at j
    have k := Live.at_depth (h.live_y (A.cut.foyer T)) 0
    simp only [Test.add_stamp,tap,Test.exact_stamp] at k
    have i := h.boot_zero 0 (-1)
    rw [zero_mul,zero_add,neg_one_mul] at i
    unfold B
    rw [add_right_comm _ _ (tap A.p.sym _)]
    exact (i.free k (Test.both (h.img.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))).use j (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

  unfold B at l r
  refine (l.stitch r (.add (.add (.add (.add
    (.retain_plain (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by rw [T.foot_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
    (by (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> simp)) (by (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> simp)) (by (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> simp)) (by (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> simp))).mono (by linarith only)

lemma floor :
    A.spark T + dues D I ≤ A.cut.charge T + 16 * P.s.fee I.vol := by
  let x := zip A.img A.p.sym
  let y := D.machine.T A.f (I.prod I) x
  let σ := T.τ.enlarge {A.p.root}
  have hx := h.R.typed_zip h.type_img h.type_p
  have v : (I.prod I).vol ≤ P.s.H := by
    have n := h.size
    rw [Shape.vol_prod] at n ⊢
    linarith only [n,K.vol_nonneg,P.s.H_pos]
  have l (d) : T.foot + tap x d ≤ T.foot + tap A.img d + tap A.p.sym d :=
    Test.both (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (tap_zip (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
  have r (d) : T.foot + tap A.img d + tap A.p.sym d ≤ T.foot + tap x d :=
    Test.both (Test.both Test.fst_le (of_zip_left A.p.sym Test.snd_le))
      (of_zip_right A.img Test.snd_le)
  have a (d) := A.p.add_good (h.fire d) h.pad d
  have g (d) : σ.Good (T.foot + tap x d) :=
    (a d).transfer (.le (l d)) (.le (r d))

  have lower : A.spark T + I.vol ≤ σ.p (T.foot + tap x 1) := by
    have i := ((g 1).bid.down (r 1)).cold (a 1)
    rwa [A.p.add_p (h.fire _) h.pad,h.spark,h.R.works.dummy_rate,one_mul] at i

  let G := T.foot + tap x + tap A.f.sym (m D) + tap y
  have price :
      (σ.enlarge {A.f.root}).p G ≤ A.cut.charge T - I.vol + P.s.dust := by
    refine Bid.cold ?_ ((A.f.add_good (g 0) h.first (m D)).tap
      ((h.R.works.known A.f _ _ hx _).trans
        (.blind (by simp only [Test.add_stamp,tap,Test.exact_stamp]
                    change tap x + tap A.f.sym ≤ _; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))) 0)
    rw [show σ.enlarge {A.f.root} = A.cut.foyer T by rw [foyer,enlarge_comm]]
    refine (h.recoup.free ((h.R.T_zip h.type_img h.type_p A.f).may _ 0)
      (tap_zip (by change tap A.y ≤ _; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by change tap A.z ≤ _; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))).down ?_
    exact Test.both (Test.both (Test.both (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
      (tap_zip (h.img.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) Test.snd_le

  have bounce := (h.R.trampoline v A.f hx (b := -1) (by norm_num)).bounce
    σ h.first T.foot (g 0)
  rw [add_neg_cancel] at bounce
  have estimate : A.spark T + I.vol + m D * E.rate D.machine.fuel ≤
      A.cut.charge T - I.vol + P.s.dust + (P.s.fee (I.prod I).vol + 3*(2*P.s.dust)) :=
    (add_le_add lower le_rfl).trans (bounce.trans (add_le_add price le_rfl))
  rw [Shape.vol_prod] at estimate
  unfold dues
  have q := P.s.ipc_fee_lb I.vol_nonneg
  have d : P.s.fee (I.vol + I.vol) ≤ 2 * P.s.fee I.vol := by
    rw [Inv.Scale.fee,Inv.Scale.fee,add_div]
    linarith only [P.s.dust_nn]
  linarith only [estimate,q,d,P.s.dust_nn]

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Launch -/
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

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

lemma send {x} (hx : D.machine.Typed I x) (t r : ℝ) (p : 0 ≤ r) :
    (A.cut.foyer T).May (tap (D.machine.T A.f I x) (t-r))
      (tap x t + tap A.f.sym (r*m D)) ((|t| + r)*P.s.dust) := by
  have i := h.R.forward I h.small A.f _ hx t (-r) (A.cut.foyer T)
  rw [abs_neg,abs_of_nonneg p,show D.machine.delay * -r = r*m D by unfold m; ring] at i
  exact i

set_option maxHeartbeats 400000 in
lemma launch (d r : ℝ) (p : 0 ≤ r) (q : 0 ≤ d+r) :
    (A.cut.foyer T).May
      (A.cut.freeze.dil r + (T.base A.x.box + tap A.out d))
      (T.base A.x.box + tap A.src d + tap A.img (d+r) +
        tap A.f.sym (r*m D) + tap A.p.sym (2*r)) ((d+5*r) * P.s.dust) := by
  let X := T.base A.x.box + tap A.src d + tap A.img (d+r) +
        tap A.f.sym (r*m D) + tap A.p.sym (2*r)
  have l : (A.cut.foyer T).May (tap A.y d) X ((d+r+r) * P.s.dust) := by
    have u := h.send h.type_img (d+r) r p
    rw [add_sub_cancel_right,abs_of_nonneg q] at u
    exact u.up (Test.both (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ Test.snd_le))

  have k : (A.cut.foyer T).May (tap A.z r) X ((2*r+r) * P.s.dust) := by
    have u := h.send h.type_p (2*r) r p
    rw [show 2*r-r=r by ring,abs_of_nonneg (by positivity : 0 ≤ 2*r)] at u
    exact u.up (Test.both Test.snd_le (Test.subleft _ Test.snd_le))
  refine ((l.add k).keep.down ?_).mono (by linarith only)
  refine Test.both ?_ (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))))
    (tap_zip (tap_left (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) (Test.subright _ Test.fst_le)))
  simp only [cut,tap,Test.add_dil,Test.exact_dil,mul_zero,mul_one]
  unfold X
  exact Test.both (Test.both (Test.both
    (Test.subtap (e := d+r) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) q)
    (Test.subleft _ (Test.subleft _ Test.snd_le)))
    (Test.subtap (e := 2*r) (Test.subleft _ Test.snd_le) (by linarith only [p])))
    (Test.subright _ Test.snd_le)

lemma lift {d : ℝ} (j : |d| ≤ 1) :
    (A.cut.foyer T).Bid none (A.cut.freeze.dil 1 + (T.base A.x.box + tap A.out d))
      (d * wr a + we a + A.spark T + dues D I + (d+5*1) * P.s.dust) := by
  let X := T.base A.x.box + tap A.src d
  have k : T.τ.Knows X T.foot := .add (.le (T.base_le _)) (Live.tap (.le h.src) d)
  have l : T.τ.Live X A.img :=
    live_right (x := A.src) ((knows_tap (d := d)).mp (.le Test.snd_le))
  have g : T.τ.Good X := A.x.slide_good a h.g.toSafe h.sub d
  have u : T.τ.Live T.foot A.img := .le h.img
  have b := A.x.slide a h.g h.sub j

  change T.τ.Bid none X _ at b
  have b' : T.τ.p (X + tap A.img (d+1)) ≤ d*wr a + we a + A.spark T := by
    have t := b.extend (by simpa using k) h.g.good u
      (tap_right (a := A.src) (d := d) Test.snd_le) (d+1) (by linarith only)
    rw [show d+1-d=1 by ring,one_mul] at t
    exact t.cold (g.tap l _)
  refine (((h.boot (g.tap l _) _ _).use (h.launch d 1 zero_le_one
    (by linarith only [(abs_le.mp j).1])) le_rfl).down Test.snd_le).mono ?_
  unfold dues
  linarith only [b']

lemma linear : (A.cut.post T).Linear A.head.ticket := by
  intro d j
  have f := h.feasible
  have g := (f.safe h.g.toSafe).slide (A.cut.mint T (Finset.mem_singleton_self _)) d
  rw [Stage.slide,show {A.head.ticket} = A.cut.give from rfl,f.base] at g ⊢
  change _ ≤ d * wr a + (we a + purse (P := P) K I)
  refine (Cut.secant (h.lift j) g).trans ?_
  unfold purse
  rw [Shape.vol_prod]
  have dg := mul_le_mul_of_nonneg_right (abs_le.mp j).2 P.s.dust_nn
  linarith only [dg,h.floor,P.s.ipc_fee_sum K.vol_nonneg I.vol_nonneg,
    P.s.ipc_fee_lb I.vol_nonneg,P.s.dust_nn]

lemma sound : A.cut.Sound T where
  toFeasible := h.feasible
  stable := h.stable
  linear _ l := (Finset.mem_singleton.mp l).symm ▸ h.linear
  absorb _ _ _ l r n := (n ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm)).elim
  swaps l r n := (n ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm)).elim

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Collect -/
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

lemma Stage.Model.project {S T : D.Stage} (g : S.Model T)
    {K I : Shape P.g} (a : Bundle P.W (K.prod I)) (x : D.Draw a.slots) (u : x.box ⊆ T.box) (v r) :
    S.wallet.q.cost v (a.proj 0 r) =
      T.τ.q (D.mode v) (widen (T.foot + tap (right (x.beam a)) r)) := by
  rw [g.cost v (a.proj 0 r) x u,watch,Draw.show_starts]
  simp only [Bundle.proj]
  erw [x.starts_const 0,test_exact,Test.exact_pull,← add_assoc,← map_add,T.restore u]
  simp only [map_add,tap,widen_exact]
  rfl

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

lemma hot (v : E.Mode) {r : ℝ} (p : 0 ≤ r) :
    (A.cut.foyer T).q v (widen ((A.cut.tape T).dil r)) ≤
      T.τ.q v (widen (T.foot + tap A.img r)) + r * dues D I + 5*r*P.s.dust := by
  have g := ((h.feasible.good h.g.toSafe).dil r).valid v
  rw [Cut.tape_dil,Cut.hold,tray_give] at g ⊢
  have b := h.bootW (h.fire r) v (r*m D) (2*r)
  have j := h.launch 0 r p (by simpa)
  rw [zero_add,zero_add] at j
  have c := b.useW j (Test.widen_mono (add_le_add (add_le_add
    (add_le_add (Test.both (T.base_le _) h.src) le_rfl) le_rfl) le_rfl))
  refine ((c.down Test.snd_le).bound g).trans ?_
  unfold dues
  exact le_of_eq (by ring)

lemma gain (v : E.Place) {r : ℝ} (p : 0 ≤ r) :
    T.τ.gap (T.foot + tap A.img r) v ≤
      (A.cut.foyer T).gain (A.cut.tape T) v + 21*r*P.s.fee I.vol := by
  have j : T.τ.p (T.foot + tap A.img r) = r * A.spark T := by
    simpa [Arm.spark] using h.g.good.H_at (.le h.img) p
  have g := h.feasible.good h.g.toSafe
  have k := g.le_gain v p
  rw [gap,g.scale p,← Cut.charge] at k
  rw [gap,j]
  have q : 5*r*P.s.dust ≤ 5*r*P.s.fee I.vol := mul_le_mul_of_nonneg_left
    (P.s.ipc_fee_lb I.vol_nonneg) (by positivity)
  linarith only [k,h.hot (some v) p, mul_le_mul_of_nonneg_left h.floor p, q]

lemma rebate {S : D.Stage} (g : S.Model T) :
    S.wallet.q.rebate P.s.B a ≤ A.cut.rebate T + purse (P := P) K I := by
  calc
    _ ≤ ∑ v, P.K.wt v * ((A.cut.foyer T).gain (A.cut.tape T) (D.place v) +
        21*P.s.B*P.s.fee I.vol) := by
      apply Finset.sum_le_sum
      intro v _
      refine mul_le_mul_of_nonneg_left ?_ (P.wt_nn v)
      rw [g.project a A.x h.sub,g.project a A.x h.sub]
      have c := h.gain (D.place v) P.s.B_pos.le
      rw [gap] at c
      let X := T.foot + tap A.img P.s.B
      have e : T.τ.q none (widen X) = T.τ.p X := congrArg (T.τ.q none) (Test.widen_plain X)
      change T.τ.q none (widen X) - T.τ.q (some (D.place v)) (widen X) ≤ _
      rwa [e]
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul]
      refine add_le_add le_rfl ?_

      have i : 0 ≤ 21*P.s.B*P.s.fee I.vol :=
        mul_nonneg (by have := P.s.B_pos; positivity) (P.s.ipc_fee_nn I.vol_nonneg)
      refine (mul_le_mul_of_nonneg_right P.wt_le i).trans ?_
      have f : 0 ≤ P.s.fee I.vol := P.s.ipc_fee_nn I.vol_nonneg
      unfold purse
      rw [← mul_assoc,Shape.vol_prod]
      exact mul_le_mul P.s.ipc_B (P.s.ipc_fee_left K.vol_nonneg _) f (by positivity)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Survey -/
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

variable {α β : Shape P.g} {U V : D.Stage} {F G : Type}
  (a : Bundle P.W α) (b : Bundle P.W β)
  (f : α.Label → F) (g : β.Label → G) (x : D.Draw a.slots) (y : D.Draw b.slots)

lemma Draw.film_read (d : ℝ) :
    x.film (a.read d f : Cold P) = tray x.box + tap (f ∘ x.beam a) d := by
  rw [film_cold]
  change x.starts 0 + _ = _
  rw [starts_zero]; rfl

namespace Stage

lemma survey (mx : x.box ⊆ U.box) (my : y.box ⊆ U.box)
    (d : Disjoint x.box y.box) (r s) :
    U.block ((a.read r f).prod (b.read s g)) (x.pair y d) =
      U.foot + tap (f ∘ x.beam a) r + tap (g ∘ y.beam b) s := by
  rw [block]
  erw [Draw.film_pair, Draw.film_read, Draw.film_read,
    Draw.pair_box, ← U.restore (Finset.union_subset mx my),tray_union d]
  simp only [add_assoc]
  erw [add_left_comm (tap _ _) (tray _)]

lemma Model.survey (m : V.Model U) (mx : x.box ⊆ U.box) (my : y.box ⊆ U.box)
    (d : Disjoint x.box y.box) (r s) :
    let T := U.foot + tap (f ∘ x.beam a) r + tap (g ∘ y.beam b) s
    U.τ.Good T ∧
    V.wallet.cold ((a.read r f).prod (b.read s g)) = U.τ.p T := by
  dsimp only
  have l : (x.pair y d).box ⊆ U.box := by
    rw [Draw.pair_box]; exact Finset.union_subset mx my

  rw [← Stage.survey a b f g x y mx my d r s]
  exact ⟨m.sound.block_good _ l,m.cold _ _ l⟩

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Trio -/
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

variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}

structure Trio (A : D.Arm a) (b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) where
  ub : D.Draw b.slots
  uk : D.Draw k.slots
  ui : D.Draw i.slots
  bk : Disjoint ub.box uk.box
  bi : Disjoint ub.box ui.box
  ki : Disjoint uk.box ui.box

namespace Trio
variable {A : D.Arm a} {b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I} (J : Trio A b k i)

def B := J.ub.beam b
def Ksig := J.uk.beam k
def Isig := J.ui.beam i
def F := right J.B
def Y := D.machine.T A.f I J.F

def minor := J.B - zip J.Ksig 0
def cable := J.Isig - J.Y
def delta := A.src - J.B
def color := A.y - J.Y
def X := A.out - zip J.Ksig J.Isig

variable (T : D.Stage)

structure Runs : Prop extends A.Loaded T where
  b_keep : J.ub.box ⊆ A.cut.keep T
  k_keep : J.uk.box ⊆ A.cut.keep T
  i_keep : J.ui.box ⊆ A.cut.keep T

def minorQ := T.τ.H T.foot J.minor
def cableQ := T.wireAt A.f J.F J.Isig
def deltaQ := T.τ.H T.foot J.delta

def bid := A.spark T + Arm.m D * E.rate D.machine.fuel +
    J.minorQ T + J.cableQ T + J.deltaQ T + 5 * P.s.dust

namespace Runs
variable {J T} (h : J.Runs T)
include h

lemma bu : J.ub.box ⊆ T.box := h.b_keep.trans (A.cut.sub T)
lemma ku : J.uk.box ⊆ T.box := h.k_keep.trans (A.cut.sub T)
lemma iu : J.ui.box ⊆ T.box := h.i_keep.trans (A.cut.sub T)
lemma ab : Disjoint A.x.box J.ub.box := (A.cut.take_dis T).symm.mono_right h.b_keep

lemma typeF : D.machine.Typed I J.F :=
  typed_right h.R (J.ub.typed_beam b h.R h.g.toSafe h.bu)
lemma b0 : tap J.B ≤ T.foot := J.ub.at_zero b h.bu
lemma k0 : tap J.Ksig ≤ T.foot := J.uk.at_zero k h.ku
lemma i0 : tap J.Isig ≤ T.foot := J.ui.at_zero i h.iu
lemma f0 : tap J.F ≤ T.foot := tap_right h.b0
lemma minor0 : tap J.minor ≤ T.foot := Test.tap_sub h.b0 (tap_zip h.k0 tap_zero)
lemma delta0 : tap J.delta ≤ T.foot := Test.tap_sub h.src h.b0

lemma ks : tap J.Ksig ≤ T.base J.ub.box := J.uk.at_side k h.ku J.bk.symm
lemma iside : tap J.Isig ≤ T.base J.ub.box := J.ui.at_side i h.iu J.bi.symm
lemma src_side : tap A.src ≤ T.base J.ub.box := A.x.at_side a h.sub h.ab

lemma liveY : (A.cut.foyer T).Live (A.deck T) J.Y :=
  (h.R.works.known _ _ _ h.typeF _).up
    (Test.both (h.f0.trans (by unfold Arm.deck; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by unfold Arm.deck; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))

lemma liveCable : (A.cut.foyer T).Live (A.deck T) J.cable :=
  Live.map₂ (h.promote (.le h.i0)) h.liveY (· - ·)

lemma liveColor : (A.cut.foyer T).Live (A.deck T) J.color := Live.map₂ h.y h.liveY (· - ·)

lemma liveX : (A.cut.foyer T).Live (A.deck T) J.X :=
  Live.map₂ (live_zip (live_left (h.promote (.le h.src))) h.y)
    (live_zip (h.promote (.le h.k0)) (h.promote (.le h.i0))) (· - ·)

lemma cableH : (A.cut.foyer T).H (A.deck T) J.cable = J.cableQ T :=
  h.H_burn (Stage.burn_live (S := T) h.R h.typeF (.le h.i0) (.le h.f0))

end Runs

variable {d : ℝ} {U : Exact E.Ω}
lemma minor_F (m : tap J.minor d ≤ U) : tap J.F d ≤ U := by
  have e : right J.minor = J.F := by
    funext w r; exact sub_zero _
  exact e ▸ tap_right m

lemma minor_left (m : tap J.minor d ≤ U) :
    tap (left J.B - J.Ksig) d ≤ U := tap_left (a := J.minor) m

lemma build (m : tap J.minor d ≤ U) (c : tap J.cable d ≤ U)
    (e : tap J.delta d ≤ U) (f : tap J.color d ≤ U) : tap J.X d ≤ U := by
  have l : tap (left A.src - left J.B) d ≤ U := tap_left (a := J.delta) e
  have l' := Test.tap_add l (J.minor_left m)
  rw [sub_add_sub_cancel] at l'
  have r := Test.tap_sub f c
  rw [color,cable, sub_sub_sub_cancel_right] at r
  exact tap_zip l' r

lemma minor_B (m : tap J.minor d ≤ U) (u : tap J.Ksig d ≤ U) :
    tap J.B d ≤ U :=
  Test.tap_of_sub _ m (tap_zip u tap_zero)

lemma cable_Y (c : tap J.cable d ≤ U) (u : tap J.Isig d ≤ U) : tap J.Y d ≤ U := by
  simpa [cable] using Test.tap_sub u c

end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Match -/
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

namespace Trio
variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {T : D.Stage}

namespace Runs
variable (h : J.Runs T)
include h

private lemma color_shift :
    (A.cut.foyer T).May (tap J.color 1) (tap J.delta 1 + tap A.f.sym) P.s.dust := by
  have u := h.send (h.R.typed_sub h.type_img h.typeF) 1 0 le_rfl
  rw [sub_zero,zero_mul,abs_one,add_zero,one_mul] at u
  exact ((h.R.T_sub A.f h.type_img h.typeF).symm.tap u).up
    (add_le_add (tap_right (a := J.delta) le_rfl) le_rfl)

lemma add_difference {U v}
    (t : Tab (A.cut.foyer T) (A.deck T) U v)
    (e : tap J.delta ≤ U) (c : tap J.color ≤ U) :
    Tab (A.cut.foyer T) (A.deck T) (U + tap J.delta 1 + tap J.color 1)
      (v + (J.deltaQ T + P.s.dust)) := by
  have l : T.τ.Live T.foot J.delta := .le h.delta0
  have q := h.good.H_bid (h.promote l)
  rw [h.H l,Arm.Loaded.deck_stamp] at q
  have q' := q.use h.color_shift (Test.both Test.snd_le (by unfold Arm.deck; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
  rw [add_assoc]
  refine t.grow q' (by rw [Arm.Loaded.deck_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (.add ?_ ?_)
    (.add (Live.tap (h.promote l) _) (Live.tap h.liveColor _))
  · exact .tap 0 1 e (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by simp)
  · exact .tap 0 1 c Test.snd_le (by simp)

set_option maxHeartbeats 400000 in
private lemma start :
    Tab (A.cut.foyer T) (A.deck T)
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y)
      (A.spark T + Arm.m D * E.rate D.machine.fuel + 2*P.s.dust) := by

  have u := h.send h.type_img 1 1 zero_le_one
  rw [sub_self,abs_one,one_mul,one_add_one_eq_two] at u
  have i := h.boot (h.fire 1) (Arm.m D) 0
  rw [zero_mul,add_zero,h.spark] at i
  exact ⟨h.good,(i.use u (Test.both (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ Test.snd_le))).down
    (Test.both (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))) (Test.subleft _ (Test.subleft _ Test.snd_le))) (Test.subleft _ Test.snd_le)) Test.snd_le),
    .add (.blind (by simp [Arm.deck])) h.y⟩

lemma match_bid :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y + tap J.X 1 +
        tap J.minor 1 + tap J.cable 1)
      (J.bid T) := by
  have l : T.τ.Live T.foot J.minor := .le h.minor0
  have t := h.start.extendOne (h.promote l) (h.minor0.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
  rw [h.H l,← minorQ] at t
  have u := h.send h.typeF 1 1 zero_le_one
  rw [sub_self,abs_one,one_mul,one_add_one_eq_two] at u
  change (A.cut.foyer T).May (tap J.Y) _ _ at u
  have t := t.append u (Test.both (J.minor_F Test.snd_le) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) h.liveY
  have t := t.extendOne h.liveCable (Test.tap_sub (h.i0.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) Test.snd_le)
  rw [h.cableH] at t
  have t := h.add_difference t (h.delta0.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (Test.tap_sub (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
  refine (t.bid.down ?_).mono (by unfold bid; linarith only)
  exact Test.both (Test.both (Test.both (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
    (J.build (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Recoup -/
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

namespace Trio
variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {T : D.Stage}

namespace Runs
variable (h : J.Runs T)
include h

private lemma x_zero {U : Exact E.Ω} (l : T.base J.ub.box ≤ U) (y : tap A.y ≤ U) :
    tap J.X ≤ U :=
  Test.tap_sub (tap_zip (tap_left (h.src_side.trans l)) y)
    (tap_zip (h.ks.trans l) (h.iside.trans l))

set_option maxHeartbeats 400000 in
private lemma right_bid :
    (A.cut.foyer T).Bid none
      (T.base J.ub.box + tap A.f.sym + tap A.p.sym + tap A.y + tap J.X +
        tap J.minor (-1) + tap J.cable (-1))
      (- wr b + we b + P.s.dust) := by
  have r := h.boot (J.ub.slide_good b h.g.toSafe h.bu (-1)) 0 0
  have p := J.ub.slide_price b h.g h.bu (d := -1) (by norm_num)
  change (A.cut.foyer T).Bid none
    (T.base J.ub.box + tap J.B (-1) + tap A.f.sym + tap A.p.sym) _ at r
  rw [zero_mul,zero_mul,add_zero,add_zero] at r
  rw [neg_one_mul] at p

  have j := Live.at_depth (h.live_y (A.cut.foyer T)) 0
  rw [Test.add_stamp,show (tap A.img).stamp 0 = tap A.img by simp,
    show (tap A.f.sym).stamp 0 = tap A.f.sym by simp] at j
  have r := (r.mono p).free j
    (Test.both ((tap_right h.src_side).trans (Test.subleft _ (Test.subleft _ Test.fst_le))) (Test.subleft _ Test.snd_le))

  have u := h.send h.typeF (-1) 0 le_rfl
  rw [sub_zero,zero_mul,abs_neg,abs_one,add_zero,one_mul] at u
  change (A.cut.foyer T).May (tap J.Y (-1)) _ _ at u

  have r := r.use u (Test.both (tap_right (a := J.B) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))) (Test.subleft _ (Test.subleft _ Test.snd_le)))
  exact r.down (Test.both (Test.both (Test.both
    (Test.both (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))) (Test.subleft _ (Test.subleft _ Test.snd_le))) (Test.subleft _ Test.snd_le))
    (h.x_zero (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))) (Test.subleft _ Test.snd_le)))
    (Test.tap_sub (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))) (tap_zip ((Test.subtap h.ks (by norm_num)).trans (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))))
      tap_zero)))
    (Test.tap_sub ((Test.subtap h.iside (by norm_num)).trans (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))))) Test.snd_le))

lemma recoup :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y + tap J.X 1 + tap J.Y)
      (J.bid T + (- wr b + we b + P.s.dust)) := by
  apply h.match_bid.stitch h.right_bid
  refine Test.Stitch.down (T := T.base J.ub.box + tap A.f.sym (Arm.m D) + tap A.p.sym +
    tap A.y + tap J.X 1 + tap J.minor + tap J.cable) ?_ ?_
  · refine .add (.add (.add (.add (.add (.add
      (.retain_plain ((T.base_le _).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by rw [T.base_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
      ?_) ?_) ?_) ?_) ?_) ?_
    all_goals (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> linarith only
  · refine Test.both (Test.both (Test.both (Test.both (Test.both ?_ (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
      (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
      (J.cable_Y Test.snd_le (h.iside.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))))
    exact (J.ub.reset b h.bu).trans (Test.both (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
      (J.minor_B (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (h.ks.trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))))

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Hybrid -/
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

namespace Trio
variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {T : D.Stage}

namespace Runs
variable (h : J.Runs T)
include h

set_option maxHeartbeats 400000 in
lemma hybrid :
    (A.cut.foyer T).Bid none
      (A.cut.tape T + tap J.X 1 + tap J.F 1)
      (A.spark T + Arm.dues D I + J.minorQ T + J.cableQ T + J.deltaQ T -
        wr b + we b + 10*P.s.dust) := by
  let G := T.foot + tap A.y + tap J.X 1
  have l : (A.cut.foyer T).Bid none
      (G + tap J.F + tap A.f.sym (Arm.m D) + tap J.Y (1 + -1) + tap A.p.sym)
      (J.bid T + (- wr b + we b + P.s.dust)) := by
    rw [add_neg_cancel]
    unfold G
    exact h.recoup.down (Test.both (Test.both (Test.both (Test.both
      (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))) (Test.subleft _ (Test.subleft _ Test.snd_le))) (Test.subleft _ Test.snd_le))
      (h.f0.trans (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))))) (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) Test.snd_le) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))

  have r : (A.cut.foyer T).Bid none
      (G.stamp 0 + tap J.F + tap A.f.sym + tap A.p.sym 1) I.vol := by
    have z := h.boot_zero 0 1
    rw [zero_mul,zero_add,one_mul] at z
    have k : (A.cut.foyer T).Knows G (A.deck T) :=
      .add (.add (.le (Test.fst_le.trans Test.fst_le)) h.y) (Live.tap h.liveX _)
    have z := z.furnish (by
      rw [Arm.Loaded.deck_stamp]
      exact Test.both Test.fst_le (Test.subtap (e := 1) Test.snd_le (by norm_num))) k
    exact z.down (Test.both (Test.both (Test.both Test.snd_le (h.f0.trans (Test.subleft _ (Test.subleft _ Test.fst_le))))
      (Test.subleft _ (Test.subleft _ Test.snd_le))) (Test.subleft _ Test.snd_le))

  have c := (h.R.trampoline h.small A.f h.typeF (b := -1) (by norm_num)).joint A.p l r
  rw [show (2:ℝ)+ -1 = 1 by norm_num] at c
  change (A.cut.foyer T).Bid none
    (G + tap J.F 1 + tap A.f.sym (Arm.m D) + tap A.p.sym 1 + tap A.z 1) _ at c
  unfold G at c
  exact (c.down (Test.both (Test.both
    (h.do_tape (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))))) (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ Test.snd_le)
      (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) Test.snd_le)
    (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))).mono (by unfold bid Arm.dues; linarith only)

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Estimate -/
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

variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {S V T : D.Stage}

abbrev Arm.one (A : D.Arm a) := A.stamp.one (K.prod I)

def Arm.compare (A : D.Arm a) (k : Bundle P.W K) (i : Bundle P.W I) : Cold P :=
  (A.one.prod (k.prod i)).read 1 (fun u r => (u r).1 - (u r).2)

lemma Arm.compare_slots (A : D.Arm a) (k : Bundle P.W K) (i : Bundle P.W I) :
    (A.compare k i).slots = (SlotList.single (.key A.port)).prod (k.prod i).slots :=
  Bundle.slots_prod A.one (k.prod i)

namespace Trio.Runs

lemma compare (h : J.Runs T) (m : V.Model (A.cut.post T)) :
    (A.cut.post T).τ.Good ((A.cut.post T).foot + tap J.X 1 + tap J.F 1) ∧
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) =
      (A.cut.post T).τ.p ((A.cut.post T).foot + tap J.X 1 + tap J.F 1) := by
  let w : D.Draw A.one.slots := Draw.single A.head
  have wb : w.box = A.cut.give := Draw.single_box _
  have ws : w.beam A.one = A.out := Draw.solo_beam A.head
  let y := Draw.duo k i J.uk J.ui J.ki
  have yk : y.box ⊆ A.cut.keep T := by
    rw [Draw.duo_box]; exact Finset.union_subset h.k_keep h.i_keep

  have d : Disjoint w.box y.box := by rw [wb]; exact h.feasible.give_dis.symm.mono_right yk
  let x := Draw.duo A.one (k.prod i) w y d
  have xu : x.box ⊆ (A.cut.post T).box := by
    rw [Draw.duo_box,wb]
    exact Finset.union_subset (A.cut.mint T) (yk.trans (A.cut.save T))
  have xb : Disjoint x.box J.ub.box := by
    rw [Draw.duo_box,wb,Draw.duo_box]
    exact (h.feasible.give_dis.symm.mono_right h.b_keep).sup_left
      (J.bk.symm.sup_left J.bi.symm)
  have c := m.survey (A.one.prod (k.prod i)) b (fun u r => (u r).1 - (u r).2)
    (fun u r => (u r).2) x J.ub xu (h.b_keep.trans (A.cut.save T)) xb 1 1
  rw [Draw.duo_beam,Draw.duo_beam,ws] at c
  exact c

lemma quote (h : J.Runs T) (m : V.Model (A.cut.post T)) :
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      J.minorQ T + J.cableQ T + J.deltaQ T - wr b + we b + 26 * P.s.fee I.vol := by
  obtain ⟨g,e⟩ := h.compare m
  rw [e]
  have q := h.hybrid
  rw [Cut.tape,← h.feasible.foot, add_assoc, add_assoc] at q
  rw [add_assoc] at g ⊢
  rw [← Test.dil_one A.cut.freeze] at q
  apply le_trans (Cut.secant q g)
  linarith only [h.floor,P.s.ipc_fee_lb I.vol_nonneg]

lemma estimate (h : J.Runs T) (p : A.cut.Pair S V T) :
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      S.wallet.q.minusK b k + S.wallet.wire b i + S.wallet.q.diff a b
        - wr b + we b + 26 * P.s.fee I.vol := by
  rw [p.pre.minusK b k J.ub J.uk h.bu h.ku J.bk,
    p.pre.wire_two b i J.ub J.ui h.bu h.iu J.bi h.fuel,
    p.pre.diff a b A.x J.ub h.sub h.bu h.ab]
  exact h.quote p.post

end Trio.Runs
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Execute -/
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

variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {S V T : D.Stage}

namespace Arm.Loaded

lemma deal (h : A.Loaded T) (g : S.Draft T A.x) :
    A.cut.Deal S T A.x := ⟨g,rfl,h.sound⟩

lemma estimate (h : A.Loaded T) (g : S.Draft T A.x)
    (has : S.wallet.Has (a.slots.prod ((k.prod i).slots.prod b.slots))) :
    (A.cut.post T).wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      S.wallet.q.minusK b k + S.wallet.wire b i + S.wallet.q.diff a b
        - wr b + we b + 26 * P.s.fee I.vol := by
  rw [Bundle.slots_prod] at has
  obtain ⟨U,x,o,u⟩ := (h.deal g).side has
  have p := (h.deal g).pair o
  obtain ⟨y,ub,d,rfl⟩ := x.unpair
  obtain ⟨uk,ui,f,rfl⟩ := y.unpair
  rw [Draw.pair_box] at d
  rw [Draw.pair_box,Draw.pair_box] at u
  let J : Trio A b k i := ⟨ub,uk,ui,
    d.symm.mono_right Finset.subset_union_left,
    d.symm.mono_right Finset.subset_union_right,f⟩
  obtain ⟨⟨r,s⟩,v⟩ : (uk.box ⊆ A.cut.keep U ∧ ui.box ⊆ A.cut.keep U) ∧
      ub.box ⊆ A.cut.keep U := by simpa only [Finset.union_subset_iff] using u
  have z : J.Runs U := ⟨h.reload p.pre.sound p.toFeasible,v,r,s⟩
  exact z.estimate p

lemma spent (h : A.Loaded T) (g : S.Draft T A.x) :
    (A.cut.post T).wallet.spent ≤ S.wallet.spent + a.slots.total toll -
      S.wallet.q.rebate P.s.B a + P.s.G * P.s.fee (K.prod I).vol := by
  have i := h.rebate g.toModel
  unfold purse at i
  apply le_trans (h.deal g).spent
  unfold Lot.bill
  linarith only [i]

private lemma overhead (a b : Bundle P.W (K.prod I)) (k : Bundle P.W K) (i : Bundle P.W I) :
    we b + 26 * P.s.fee I.vol ≤
      P.s.G * (we a + we b + we k + we i + P.s.fee (K.prod I).vol) := by
  rw [Shape.vol_prod]
  have h := mul_le_mul_of_nonneg_right P.s.G_one (we_nn b)
  have q := mul_le_mul_of_nonneg_left
    (show we b ≤ we a + we b + we k + we i by linarith only [we_nn a,we_nn k,we_nn i])
    (Nat.cast_nonneg (α := ℝ) P.s.G)
  rw [mul_add]
  exact add_le_add ((one_mul _).symm.le.trans (h.trans q)) (P.s.ipc_fee_sum K.vol_nonneg I.vol_nonneg)

lemma execution (h : A.Loaded T) (g : S.Draft T A.x)
    (has : S.wallet.Has ((a.slots.prod (k.prod i).slots).prod b.slots)) :
    ∃ V W : D.Stage, V.State ∧ W.State ∧
      Execution S.wallet a b k i V.wallet W.wallet A.stamp := by
  have d := h.deal g
  let V := A.cut.post T
  have mint : S.wallet.Mint V.wallet A.port true 1 := d.mint _ _ _ (by decide) rfl rfl (by
    change 1 ≤ stock {A.head.ticket} _
    rw [stock_sum, Finset.sum_singleton, ite_eq_left (by rfl)])
  have use : V.wallet.Has ((A.compare k i).prod (b.proj 0 1)).slots := by
    rw [Block.slots_prod,compare_slots]
    exact d.receipt.with_mint_extra mint has
  obtain ⟨W,s,r,u⟩ := d.state.peel h.R _ _ use
  rw [compare_slots] at r

  refine ⟨V,W,d.state,s,d.receipt.toMove,mint,rfl,le_rfl,h.spent g,
    d.receipt.then_mint mint r, ?_⟩
  change (A.cut.post T).wallet.cold (A.compare k i) ≤
    _ - W.wallet.cold (b.proj 0 1) + _
  have rhs := h.estimate (b := b) (k := k) (i := i) g
    (has.of_bag (by simp [SlotList.bag_prod,add_assoc]))
  linarith only [u,rhs,overhead a b k i]

end Arm.Loaded

lemma Stage.State.execute (R : D.Ready) (g : S.State)
    (a b : Bundle P.W (K.prod I)) (k : Bundle P.W K) (i : Bundle P.W I)
    (size : (K.prod I).vol ≤ P.s.H / 4)
    (has : S.wallet.Has ((a.prod (k.prod i)).slots.prod b.slots)) :
    ∃ V W : D.Stage, ∃ s, V.State ∧ W.State ∧
      Execution S.wallet a b k i V.wallet W.wallet s := by
  rw [Bundle.slots_prod] at has
  obtain ⟨T,x,d⟩ := g.draft R has.left.left
  obtain ⟨A,h,rfl⟩ := Arm.Loaded.load (a := a) R d.sound x d.sub size
  obtain ⟨V,W,q⟩ := h.execution d has
  exact ⟨V,W,_,q⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end

/- OAI.NumberTheory.EllipticRank.IPC.Bank -/
namespace OAI.NumberTheory.EllipticRank.IPC.Expedition

open OAI.NumberTheory.EllipticRank.Inv LEX

theorem Ready.bank {E : Env} {P : Palette} {D : Expedition E P} (R : D.Ready) :
    Nonempty (P.Bank D.extra) := by
  exact ⟨{
    good := D.GoodWallet
    start := R.start
    sound := by
      rintro _ ⟨_,g,rfl⟩
      exact g.sound R
    peel := by
      rintro _ ⟨_,g,rfl⟩ A B h
      obtain ⟨_,v,p,q⟩ := g.peel R A B h
      exact ⟨_,v.wallet_good,p.toMove,q⟩
    produce := by
      rintro _ ⟨_,g,rfl⟩ _ _ a img n hn size nh h
      obtain ⟨_,_,v,p⟩ := g.produce R a img n hn size nh h
      exact ⟨_,_,v.wallet_good,p⟩
    execute := by
      rintro _ ⟨_,g,rfl⟩ _ _ a b k i size h
      obtain ⟨_,_,_,v,u,e⟩ := g.execute R a b k i size h
      exact ⟨_,_,_,v.wallet_good,u.wallet_good,e⟩
  }⟩

end OAI.NumberTheory.EllipticRank.IPC.Expedition
