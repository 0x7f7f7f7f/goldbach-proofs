import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureOaiPort07.OAI_LinearAlgebra_TensorProduct_Induction
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase19
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase13
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Continuous
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase20

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Inv_Book -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Tokens to prepare in advance, closed under ancestors and siblings.
We price cuts for every fork present here. -/
structure Cabinet (P : Palette) where
  tokens : Finset P.C.Tok
  size : tokens.card ≤ P.s.T ^ 3
  good {t} : t ∈ tokens → P.Good t
  down {f : P.C.Fork} {b : Bool} : f.child b ∈ tokens →
    (∀ b', f.child b' ∈ tokens) ∧ f.src.All (· ∈ tokens)

/-- Finite ticket book. We price every menu using cabinet tokens and every cut
in the cabinet; also the listed joints and trades. -/
structure Book (P : Palette) extends Cabinet P where
  joints : Finset P.Joint
  nj : joints.card ≤ P.s.M
  joint {j} : j ∈ joints → ∀ i, (j.list.slot i).slots.All (Catalog.Slot.All (· ∈ tokens))
  trades : Finset P.Trade
  nt : trades.card ≤ P.s.M ^ 2
  ne : trades.Nonempty
  input {t} : t ∈ trades → t.input.All (· ∈ tokens)
  output {t} : t ∈ trades → t.output.All (· ∈ tokens)

namespace Cabinet

variable {C : P.Cabinet} {f : P.C.Fork}

/-- Fork present (both outputs in cabinet and thus also inputs). -/
def Knows (C : P.Cabinet) (f : P.C.Fork) : Prop := f.k ∈ C.tokens

theorem knows_of {b} (h : f.child b ∈ C.tokens) : C.Knows f :=
  (C.down h).1 false

theorem Knows.child (h : C.Knows f) (b) : f.child b ∈ C.tokens := (C.down h).1 b

theorem Knows.src (h : C.Knows f) : f.src.All (· ∈ C.tokens) := (C.down h).2

theorem Knows.good (h : C.Knows f) : P.GoodFork f :=
  (good_child false).mp (C.good h)

/-- Cabinet tokens, plus all primitives. -/
def Visible (C : P.Cabinet) (t : P.C.Tok) : Prop :=
  t ∈ C.tokens ∨ ∃ k, t = .seed k

theorem Visible.good {t} (h : C.Visible t) : P.Good t := by
  rcases h with h|⟨k,rfl⟩
  · exact C.good h
  · exact good_seed k

theorem Visible.knows {b} (h : C.Visible (f.child b)) : C.Knows f := by
  rcases h with h|⟨k,e⟩
  · exact knows_of h
  · have := congrArg Catalog.Tok.view e
    simp at this

/-- Visible slots. -/
def Fits (C : P.Cabinet) (l : SlotList P.C.tokens.Slot) : Prop :=
  l.All (Catalog.Slot.All C.Visible)

theorem fits_of_lot {l : SlotList P.C.Tok} (h : l.All (· ∈ C.tokens)) :
    C.Fits (l.map .key) :=
  fun i => show C.Visible (l.slot i) from .inl (h i)

theorem fits_of_mem {l : SlotList P.C.tokens.Slot} (h : l.All (Catalog.Slot.All (· ∈ C.tokens))) :
    C.Fits l := by
  refine h.imp ?_
  rintro (_|_)
  · exact fun h => Or.inl h
  · exact fun _ => trivial

theorem Fits.prod {l m} (h : C.Fits l) (k : C.Fits m) :
    C.Fits (l.prod m) :=
  (SlotList.all_prod ..).mpr ⟨h,k⟩

end Cabinet

namespace Book

variable (B : P.Book)

theorem split {f h earn} (t : Trade.split f h earn ∈ B.trades) :
    B.Knows f :=
  B.output t (Sum.inl ())

theorem fits {j} (h : j ∈ B.joints) (i) :
    B.Fits (j.list.slot i).slots :=
  Cabinet.fits_of_mem (B.joint h i)

/-- Price-table requirements alone. -/
structure Quoted (E : P.Extra) (p : P.Table) : Prop where
  blanket : P.Blanket p
  menu {m : P.Menu} : m.keys ⊆ B.tokens → Prices E m p
  cut {f} : B.Knows f → Cut p f
  joint {j} : j ∈ B.joints → j.Adds p

/-- The book is solved if all trades can additionally be priced by height. -/
def Solved (E : P.Extra) : Prop :=
  ∃ (p : P.Table) (h : P.C.Tok → ℝ), B.Quoted E p ∧ Cap h ∧ ∀ t ∈ B.trades, t.Honest p h

end Book

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Quote_Convex -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {E : P.Extra} {B : P.Book} {p q : P.Table}
variable (m : Blend)

theorem Blanket.blend (l : P.Blanket p) (r : P.Blanket q) :
    P.Blanket (m.of p q) where
  mono c v _ _ _ _ h := by apply m.le (l.mono c v h) (r.mono c v h) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  reindex e v s t := by apply m.eq (l.reindex e v s t) (r.reindex e v s t) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  bound v A _ h c := by apply m.abs (l.bound v A h c) (r.bound v A h c) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  fresh a := by apply m.abs (l.fresh a) (r.fresh a) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))

theorem local_blend {c e} (l : Db.Local p c e) (r : Db.Local q c e) :
    Db.Local (m.of p q) c e where
  zero v := by apply m.eq (l.zero v) (r.zero v) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  stitch h := by apply m.le (l.stitch h) (r.stitch h) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  scale k hk s t := by apply m.eq (l.scale k hk s t) (r.scale k hk s t) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  upper h := by apply m.le (l.upper h) (r.upper h) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))

theorem Prices.blend {a} (l : Prices E a p) (r : Prices E a q) :
    Prices E a (m.of p q) where
  supports c h := local_blend m (l.supports c h) (r.supports c h)
  cap t h := by apply m.le (l.cap t h) (r.cap t h) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  abs_self t h := by apply m.le (l.abs_self t h) (r.abs_self t h) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  extra := m.mem (convex_convexHull ..) l.extra r.extra

theorem Cut.blend {f} (l : Cut p f) (r : Cut q f) :
    Cut (m.of p q) f where
  proj := by apply m.abs (l.proj) (r.proj) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  rate := by apply m.abs (l.rate) (r.rate) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  abs_ker := by apply m.le (l.abs_ker) (r.abs_ker) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  abs_img := by apply m.le (l.abs_img) (r.abs_img) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))

theorem Joint.Adds.blend {j} (l : Joint.Adds p j) (r : Joint.Adds q j) :
    Joint.Adds (m.of p q) j := by
  apply m.abs l r <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))

theorem Cap.blend {u v : P.C.Tok → ℝ} (l : P.Cap u) (r : P.Cap v) :
    P.Cap (m.of u v) where
  nn t := by apply m.le (l.nn t) (r.nn t) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  le t := by apply m.le (l.le t) (r.le t) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  offer k := by apply m.le (l.offer k) (r.offer k) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))

/-- Blend tables satisfying the quote laws. -/
theorem Book.Quoted.blend (l : B.Quoted E p) (r : B.Quoted E q) :
    B.Quoted E (m.of p q) where
  blanket := l.blanket.blend m r.blanket
  menu h := (l.menu h).blend m (r.menu h)
  cut h := (l.cut h).blend m (r.cut h)
  joint h := (l.joint h).blend m (r.joint h)

/-- Payoffs affine in block prices. -/
theorem Trade.payoff_blend (t : P.Trade) :
    m.Mix (t.payoff p) (t.payoff q) (t.payoff (m.of p q)) := by
  cases t with
  | reset => rw [payoff,payoff,payoff]; ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  | split f g earn => cases earn <;> rw [payoff,payoff,payoff] <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))
  | _ => rw [payoff,payoff,payoff]; ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]) <;> (with_reducible_and_instances repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.sub | apply Blend.mul | apply Blend.div | apply Blend.neg | apply Blend.total | apply Blend.avg | intro))

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Filing -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

private theorem closure_bounds (s : Scale) :
    2 ≤ s.M ∧ (s.l : ℝ) ≤ s.M ∧ 0 < s.L := by
  have a : (2 : ℝ) ≤ s.l := by
    exact_mod_cast (show 2 ≤ s.l from (by decide : 2 ≤ 10^6).trans (s.large.trans s.J_le))
  have b : 1 ≤ (s.l : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans a
  have c : (s.l : ℝ) ≤ s.L := (le_self_pow₀ b (by decide : (32 : ℕ) ≠ 0)).trans s.l_le
  have d : s.L ≤ s.G := (le_self_pow₀ (b.trans c) (by decide : (32 : ℕ) ≠ 0)).trans s.L_le
  have e : (s.G : ℝ) ≤ s.M :=
    (le_self_pow₀ ((b.trans c).trans d) (by decide : (64 : ℕ) ≠ 0)).trans s.G_le
  have f := c.trans (d.trans e)
  exact ⟨by exact_mod_cast a.trans f, f, zero_lt_one.trans_le (b.trans c)⟩

variable {P : Palette}

namespace Filing

open scoped Classical

structure Closed (s : Finset P.C.Tok) : Prop where
  good : ∀ t ∈ s, P.Good t
  down (f : P.C.Fork) (b) : f.child b ∈ s → (∀ a, f.child a ∈ s) ∧ f.src.All (· ∈ s)

theorem Closed.biUnion {ι : Type*} (s : Finset ι) (c : ι → Finset P.C.Tok)
    (hc : ∀ i ∈ s, Closed (c i)) :
    Closed (s.biUnion c) where
  good t h := by
    obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp h
    exact (hc i m).good t h
  down f b h := by
    obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,d⟩ := (hc i m).down _ _ h
    exact ⟨fun j => Finset.mem_biUnion.mpr ⟨i,m,a j⟩,
      fun j => Finset.mem_biUnion.mpr ⟨i,m,d j⟩⟩

theorem Closed.insertFork {s : Finset P.C.Tok} (hs : Closed s)
    (f : P.C.Fork) (g : P.GoodFork f) (a : f.src.All (· ∈ s)) :
    Closed (s ∪ Finset.univ.image f.child) where
  good t h := by
    rcases Finset.mem_union.mp h with l|h
    · exact hs.good t l
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
      exact g.child b

  down f' b h := by
    rcases Finset.mem_union.mp h with l|h
    · obtain ⟨t,d⟩ := hs.down _ _ l
      exact ⟨fun j => Finset.mem_union_left _ (t j),
        fun j => Finset.mem_union_left _ (d j)⟩
    · obtain ⟨_,_,e⟩ := Finset.mem_image.mp h
      have eq := congrArg Catalog.Tok.view e
      rw [Catalog.Tok.view_child,Catalog.Tok.view_child] at eq
      have ef := (Prod.mk.inj (Sum.inr.inj eq)).1
      subst f'
      exact ⟨fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        fun j => Finset.mem_union_left _ (a j)⟩

theorem bi_size {ι α : Type*} [DecidableEq α] (s : Finset ι) (c : ι → Finset α)
    {n} (h : ∀ i ∈ s, (c i).card ≤ n) :
    (s.biUnion c).card ≤ s.card * n :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum h).trans_eq (by simp))

/-- Close up from one token: closed-set size bounded in terms of depth and M. -/
theorem one (t : P.C.Tok) (ht : P.Good t) :
    ∀ d, t.depth ≤ d → ∃ s, Closed s ∧ t ∈ s ∧ s.card ≤ (P.s.M ^ 2)^d := by
  have m : 1 ≤ P.s.M ^ 2 := one_le_pow₀ (show 1 ≤ P.s.M from P.s.M_pos)
  induction t using Catalog.Tok.induction with
  | seed k =>
    intro d _
    refine ⟨{.seed k}, ⟨?_,?_⟩, by simp, by simpa using one_le_pow₀ (n := d) m⟩
    · simpa using ht
    · intro f b h
      have := congrArg Catalog.Tok.view (Finset.mem_singleton.mp h)
      simp at this

  | child f b ih =>
    intro d hd
    rw [Catalog.Fork.depth_child] at hd
    cases d with
    | zero => simp [Catalog.Fork.depth] at hd
    | succ d =>
      have g := (good_child b).mp ht
      choose s c hit bound using fun i => ih i (g.arg i) d
        (Nat.le_of_lt_succ ((f.arg_lt i).trans_le hd))
      have cs := Closed.biUnion Finset.univ s fun i _ => c i
      have arg : f.src.All (· ∈ Finset.univ.biUnion s) :=
        fun i => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hit i⟩
      refine ⟨_,cs.insertFork f g arg,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)),
        (Finset.card_union_le ..).trans ((Nat.add_le_add
          (bi_size _ s (fun i _ => bound i)) Finset.card_image_le).trans ?_)⟩
      rw [Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,pow_succ]
      have m2 := (closure_bounds P.s).1
      have ma : f.n + 2 ≤ P.s.M ^ 2 := by
        rw [sq]
        refine (Nat.add_le_add g.n m2).trans ?_
        rw [← two_mul]
        exact Nat.mul_le_mul_right _ m2
      have two := Nat.mul_le_mul_right 2 (one_le_pow₀ (n := d) m)
      rw [one_mul] at two
      calc
        _ ≤ (P.s.M^2)^d * f.n + (P.s.M^2)^d * 2 := by rw [mul_comm f.n]; exact Nat.add_le_add_left two _
        _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ ma

/-- Include any small set of good tokens in a cabinet. -/
theorem cabinet (u : Finset P.C.Tok)
    (small : u.card ≤ P.s.T)
    (g : ∀ t ∈ u, P.Good t) :
    ∃ C : P.Cabinet, u ⊆ C.tokens := by
  choose s c hit bound using fun t : {t // t ∈ u} =>
    one _ (g t.1 t.2) _ (g t.1 t.2).2
  have cs := Closed.biUnion u.attach s fun t _ => c t
  refine ⟨⟨_,?_,fun h => cs.good _ h,fun h => cs.down _ _ h⟩,?_⟩

  · refine (bi_size _ s (fun t _ => bound t)).trans ?_
    rw [Finset.card_attach,pow_right_comm]
    change u.card * P.s.T^2 ≤ _
    rw [pow_succ' P.s.T 2]
    exact Nat.mul_le_mul_right _ small
  · exact fun t h => Finset.mem_biUnion.mpr
      ⟨⟨t,h⟩,Finset.mem_attach _ _,hit ⟨t,h⟩⟩

end Filing
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_BookReduction -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

private theorem filing_bounds (s : Scale) :
    2 ≤ s.M ∧ (s.l : ℝ) ≤ s.M ∧ 0 < s.L := by
  have a : (2 : ℝ) ≤ s.l := by
    exact_mod_cast (show 2 ≤ s.l from (by decide : 2 ≤ 10^6).trans (s.large.trans s.J_le))
  have b : 1 ≤ (s.l : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans a
  have c : (s.l : ℝ) ≤ s.L := (le_self_pow₀ b (by decide : (32 : ℕ) ≠ 0)).trans s.l_le
  have d : s.L ≤ s.G := (le_self_pow₀ (b.trans c) (by decide : (32 : ℕ) ≠ 0)).trans s.L_le
  have e : (s.G : ℝ) ≤ s.M :=
    (le_self_pow₀ ((b.trans c).trans d) (by decide : (64 : ℕ) ≠ 0)).trans s.G_le
  have f := c.trans (d.trans e)
  exact ⟨by exact_mod_cast a.trans f, f, zero_lt_one.trans_le (b.trans c)⟩

variable {P : Palette}

namespace Filing
open scoped Classical

def Licensed (C : P.Cabinet) : P.Ticket → Prop
  | .menu m => m.keys ⊆ C.tokens
  | .cut f _ => C.Knows f
  | .trade t => t.input.All (· ∈ C.tokens) ∧ t.output.All (· ∈ C.tokens)
  | .add j => ∀ i, (j.list.slot i).slots.All (Catalog.Slot.All (· ∈ C.tokens))

private theorem footprint (x : SlotList P.C.tokens.Slot)
    (h : x.All (Catalog.Slot.All P.Good)) :
    ∃ s : Finset P.C.Tok,
      s.card ≤ x.size ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ s' : Finset P.C.Tok, s ⊆ s' → x.All (Catalog.Slot.All (· ∈ s')) := by
  let k : P.C.tokens.Slot → Finset P.C.Tok
    | .key t => {t}
    | .aux _ => ∅
  refine ⟨Finset.univ.biUnion (fun i => k (x.slot i)),?_,?_,?_⟩
  · refine (bi_size _ _ (n := 1) (fun i _ => ?_)).trans ?_
    · cases x.slot i <;> simp [k]
    · rw [mul_one,Finset.card_univ]; exact le_rfl
  · intro t ht
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp ht
    specialize h i
    change t ∈ k (x.slot i) at m
    revert h m
    cases x.slot i <;> simp [k,Catalog.Slot.all_key,Catalog.Slot.all_aux]
    rintro h rfl; exact h

  · intro s h i
    have sub : k (x.slot i) ⊆ s := fun t m =>
      h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)
    revert sub
    cases x.slot i <;> simp [k,Catalog.Slot.all_key,Catalog.Slot.all_aux]

/-- Collect tokens needed by one ticket. -/
private theorem distill (q : P.Ticket) :
    ∃ s : Finset P.C.Tok, s.card ≤ P.s.M ^ 5 ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ C : P.Cabinet, s ⊆ C.tokens → Licensed C q := by
  cases q with
  | menu m => exact ⟨m.keys,m.card.trans (le_self_pow₀ (show 1 ≤ P.s.M from P.s.M_pos) (by decide)),m.good,fun _ h => h⟩
  | cut f g =>
    exact ⟨{f.k},by rw [Finset.card_singleton]; exact one_le_pow₀ (show 1 ≤ P.s.M from P.s.M_pos),
      by simpa using g.child false,fun _ h => h (Finset.mem_singleton_self _)⟩
  | trade t =>
    obtain ⟨s,l,g,r⟩ := footprint ((t.input.prod t.output).map .key) (by
      simpa only [SlotList.all_map,Catalog.Slot.all_key,SlotList.all_prod] using And.intro t.in_good.2 t.out_good.2)
    simp only [SlotList.size_map,SlotList.size_prod,SlotList.all_map,Catalog.Slot.all_key,SlotList.all_prod] at l r
    refine ⟨s,l.trans ?_,g,fun _ h => r _ h⟩
    calc
      _ ≤ P.s.M + P.s.M := Nat.add_le_add t.in_good.1 t.out_good.1
      _ = 2 * P.s.M := (two_mul _).symm
      _ ≤ P.s.M * P.s.M := Nat.mul_le_mul_right _ (filing_bounds P.s).1
      _ = P.s.M^2 := (sq _).symm
      _ ≤ P.s.M^5 := pow_le_pow_right₀ (show 1 ≤ P.s.M from P.s.M_pos) (by decide)
  | add j =>
    obtain ⟨s,l,g,r⟩ := footprint (Block.pi j.list.slot).slots (by
      simpa only [Block.slots_pi,SlotList.all_pi] using j.good)
    simp only [Block.slots_pi,SlotList.all_pi] at r
    exact ⟨s,l.trans j.total,g,fun _ h => r _ h⟩

def txs : P.Ticket → Finset P.Trade
  | .trade t => {t}
  | _ => ∅

def adds : P.Ticket → Finset P.Joint
  | .add j => {j}
  | _ => ∅

end Filing

open Filing

/-- Reduce to solving books: collect tokens required by given tickets,
close cabinet, ensure trades nonempty. -/
theorem of_books {E : P.Extra} (hs : ∀ B : P.Book, B.Solved E) : Contract E := by
  classical
  intro s card
  choose u bd g lic using distill (P := P)
  obtain ⟨C,h⟩ := cabinet (s.biUnion u) (by
    refine (bi_size _ _ (fun q _ => bd q)).trans ?_
    refine (Nat.mul_le_mul_right _ card).trans ?_
    rw [← pow_succ', Scale.T]
    exact pow_le_pow_right₀ (show 1 ≤ P.s.M from P.s.M_pos)
      (Nat.le_trans (by decide : 5 + 1 ≤ 10^6) P.s.large)) (by
      intro t m
      obtain ⟨q,_,m⟩ := Finset.mem_biUnion.mp m
      exact g q _ m)
  have L {q} (hq : q ∈ s) : Licensed C q :=
    lic q C (fun _ m => h (Finset.mem_biUnion.mpr ⟨q,hq,m⟩))
  let J := s.biUnion adds
  let T := insert (Trade.idle P) (s.biUnion txs)
  have jint : ∀ j ∈ J, Licensed C (.add j) := by
    intro j m
    obtain ⟨q,hq,hj⟩ := Finset.mem_biUnion.mp m
    cases q <;> simp [adds] at hj
    subst j; exact L hq
  have tr : ∀ t ∈ T, Licensed C (.trade t) := by
    intro t m
    rcases Finset.mem_insert.mp m with e|m
    · subst t; exact ⟨SlotList.all_nil,SlotList.all_nil⟩
    obtain ⟨q,hq,ht⟩ := Finset.mem_biUnion.mp m
    cases q <;> simp [txs] at ht
    subst t; exact L hq
  let B : P.Book := {
    toCabinet := C
    joints := J
    nj := (bi_size s adds (n := 1) (by intro q _; cases q <;> simp [adds])).trans (by rwa [mul_one])
    joint := jint _
    trades := T

    nt := by
      have st := bi_size s txs (n := 1) (by intro q _; cases q <;> simp [txs])
      rw [mul_one] at st
      refine (Finset.card_insert_le ..).trans ?_
      calc
        _ ≤ P.s.M + P.s.M := Nat.add_le_add (st.trans card) P.s.M_pos
        _ = 2 * P.s.M := (two_mul _).symm
        _ ≤ P.s.M * P.s.M := Nat.mul_le_mul_right _ (filing_bounds P.s).1
        _ = _ := (sq _).symm
    ne := Finset.insert_nonempty ..
    input m := (tr _ m).1
    output m := (tr _ m).2 }
  obtain ⟨p,r,hp,hr,honest⟩ := hs B
  refine ⟨p,r,hp.blanket,hr,fun q m => ?_⟩
  cases q with
  | menu => exact hp.menu (L m)
  | cut => exact hp.cut (L m)
  | trade t =>
    exact honest t (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_,m,Finset.mem_singleton_self _⟩))
  | add j =>
    have : j ∈ J := Finset.mem_biUnion.mpr ⟨_,m,Finset.mem_singleton_self _⟩
    exact hp.joint this

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Probe -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Cold block on tokens. -/
abbrev QueryBlock (P : Palette) := Block P.C.tokens.Sym Clock.dry

namespace Cabinet

/-- Small list of visible slots. Domain for marginals when quoting. -/
structure Small (C : P.Cabinet) (l : SlotList P.C.tokens.Slot) : Prop where
  size : l.size ≤ P.s.M^5
  fits : C.Fits l

/-- Small block, depth-clamped so price will be bounded. -/
structure Probe (C : P.Cabinet) {Q : Ports} (A : Block P.C.tokens.Sym Q) : Prop
    extends Small C A.slots where
  clamp : A.Clamp P.s.M

variable {C : P.Cabinet}

theorem Small.sub {l m} (h : C.Small l) (le : m.bag ≤ l.bag) : C.Small m :=
  ⟨(SlotList.size_mono le).trans h.size, SlotList.All.sub h.fits le⟩

theorem small_of_menu {m : P.Menu} (inc : m.keys ⊆ C.tokens) {l} (h : m.fits l) :
    C.Small l := by
  refine ⟨h.1, SlotList.All.imp h.2 ?_⟩
  rintro (t|_)
  · exact Or.imp (fun ht => inc ht) id
  · exact id

theorem small_single {s} (h : Catalog.Slot.All C.Visible s) : C.Small (.single s) :=
  ⟨by rw [SlotList.size_single]; exact one_le_pow₀ (show 1 ≤ P.s.M from P.s.M_pos), fun _ => h⟩

theorem small_key {t} (h : C.Visible t) : C.Small (.single (.key t)) :=
  small_single h

theorem Knows.small {f : P.C.Fork} (h : C.Knows f) : C.Small f.input.slots :=
  ⟨show f.src.size ≤ _ from h.good.size.trans (le_self_pow₀ (show 1 ≤ P.s.M from P.s.M_pos) (by decide)), fits_of_lot h.src⟩

theorem visible_offer (C : P.Cabinet) (s : P.C.Slot) :
    (P.C.offer.slot s).All C.Visible := by
  cases s with
  | key k => exact show C.Visible (.seed k) from .inr ⟨k,rfl⟩
  | aux _ => trivial

theorem fits_fresh (C : P.Cabinet) (l : SlotList P.C.Slot) :
    C.Fits (l.map P.C.offer.slot) :=
  fun _ => visible_offer ..

theorem fits_nil (C : P.Cabinet) : C.Fits (.nil _) := SlotList.all_nil

theorem fits_pi {ι : Type} [Fintype ι] {l : ι → SlotList P.C.tokens.Slot}
    (h : ∀ i, C.Fits (l i)) : C.Fits (.pi l) :=
  (SlotList.all_pi ..).mpr h

end Cabinet

theorem Book.probe (B : P.Book) {j} (h : j ∈ B.joints) (i) :
    B.Probe (j.list.slot i) :=
  ⟨⟨j.size_slot i,B.fits h i⟩,j.clamp i⟩

theorem Book.small (B : P.Book) {j} (h : j ∈ B.joints) :
    B.Small (Block.pi j.list.slot).slots :=
  ⟨j.total, Cabinet.fits_pi (B.fits h)⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Atom -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

private theorem atom_bounds (s : Scale) :
    2 ≤ s.M ∧ (s.l : ℝ) ≤ s.M ∧ 0 < s.L := by
  have a : (2 : ℝ) ≤ s.l := by
    exact_mod_cast (show 2 ≤ s.l from (by decide : 2 ≤ 10^6).trans (s.large.trans s.J_le))
  have b : 1 ≤ (s.l : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans a
  have c : (s.l : ℝ) ≤ s.L := (le_self_pow₀ b (by decide : (32 : ℕ) ≠ 0)).trans s.l_le
  have d : s.L ≤ s.G := (le_self_pow₀ (b.trans c) (by decide : (32 : ℕ) ≠ 0)).trans s.L_le
  have e : (s.G : ℝ) ≤ s.M :=
    (le_self_pow₀ ((b.trans c).trans d) (by decide : (64 : ℕ) ≠ 0)).trans s.G_le
  have f := c.trans (d.trans e)
  exact ⟨by exact_mod_cast a.trans f, f, zero_lt_one.trans_le (b.trans c)⟩

variable {P : Palette}

abbrev Question (P : Palette) (v : Option P.K.V) :=
  Block P.C.tokens.Sym (P.K.ports v)

open scoped Classical

/-- Probe of interest for reset discrepancy or split rebate. Nil for cash. -/
def Trade.atom (v : Option P.K.V) : P.Trade → P.Question v
  | .reset x y .. => x.diff y
  | .split f .. => f.input.proj 0 P.s.B
  | .cash .. => .nil

abbrev Joint.part (j : P.Joint) (i : j.list.I) (v : Option P.K.V) :
    P.Question v :=
  if h : j.v = v then h ▸ j.list.slot i else .nil

namespace Cabinet

theorem small_nil (C : P.Cabinet) : C.Small (.nil _) :=
  ⟨by rw [SlotList.size_nil]; exact Nat.zero_le _,C.fits_nil⟩

theorem probe_nil (C : P.Cabinet) {Q : Ports} : C.Probe (.nil (P := Q)) :=
  ⟨C.small_nil,Block.clamp_nil⟩

end Cabinet

namespace Book

/-- Selected probes: individual components of joint requests and trade probes.
Target stabilization on these (cold) and use them for smoothing (hot).
Note that no need to stabilize coupon asks. -/
def atoms (B : P.Book) (v) : Finset (P.Question v) :=
  B.trades.image (Trade.atom v) ∪
    B.joints.biUnion (fun j => Finset.univ.image (fun i => j.part i v))

variable (B : P.Book)

theorem atoms_card (v) : (B.atoms v).card ≤ P.s.M^3 := by
  refine (Finset.card_union_le ..).trans ((Nat.add_le_add
    (Finset.card_image_le.trans B.nt)
    (Finset.card_biUnion_le_card_mul B.joints _ P.s.M (fun j _ =>
      Finset.card_image_le.trans (by rw [Finset.card_univ]; exact j.size)))).trans ?_)
  calc
    _ ≤ P.s.M^2 + P.s.M * P.s.M := Nat.add_le_add_left (Nat.mul_le_mul_right _ B.nj) _
    _ = 2 * P.s.M^2 := by ring
    _ ≤ P.s.M * P.s.M^2 := Nat.mul_le_mul_right _ (atom_bounds P.s).1
    _ = _ := by ring

theorem trade_atom {t} (h : t ∈ B.trades) (v) : t.atom v ∈ B.atoms v :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem joint_atom {j} (h : j ∈ B.joints) (i) : j.list.slot i ∈ B.atoms j.v := by
  have e : j.list.slot i = j.part i j.v := by simp [Joint.part]
  rw [e]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j,h,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)

theorem small_reset {α : Shape P.g} {x y : Bundle P.C.tokens α} {hx hy}
    (h : Trade.reset x y hx hy ∈ B.trades) :
    B.Small (x.slots.prod y.slots) := by
  have xfit : B.Fits x.slots := Cabinet.fits_of_lot (B.input h)
  have yfit : B.Fits y.slots := Cabinet.fits_of_lot (B.output h)
  refine ⟨?_,xfit.prod yfit⟩
  simp only [SlotList.size_prod,Bundle.slots_eq,SlotList.size_map]
  calc
    _ ≤ P.s.M + P.s.M := Nat.add_le_add hx.1 hy.1
    _ = 2 * P.s.M := (two_mul _).symm
    _ ≤ P.s.M * P.s.M := Nat.mul_le_mul_right _ (atom_bounds P.s).1
    _ = P.s.M^2 := (sq _).symm
    _ ≤ P.s.M^5 := pow_le_pow_right₀ (show 1 ≤ P.s.M from P.s.M_pos) (by decide)

theorem trade_probe {t} (h : t ∈ B.trades) (v) : B.Probe (t.atom v) := by
  cases t with
  | reset x y _ _ =>
    rw [Trade.atom]
    refine ⟨?_,Bundle.clamp_diff x y (Nat.one_le_cast.mpr P.s.M_pos)⟩
    rw [Bundle.slots_diff]
    exact B.small_reset h
  | split f _ _ =>
    exact ⟨(B.split h).small,Bundle.clamp_proj _ _ _ (by rw [abs_zero]; exact Nat.cast_nonneg _) (P.s.B_le.trans (atom_bounds P.s).2.1)⟩
  | _ => exact Cabinet.probe_nil _

theorem atom {v} {A} (a : A ∈ B.atoms v) : B.Probe A := by
  rcases Finset.mem_union.mp a with a|a
  · obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp a
    exact B.trade_probe h _
  · obtain ⟨j,h,m⟩ := Finset.mem_biUnion.mp a
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp m
    unfold Joint.part
    split
    · subst v
      exact B.probe h i
    · exact Cabinet.probe_nil _

variable {ι : Type} [Fintype ι]

theorem pi_fits {v} {A : ι → P.Question v} (a : ∀ i, A i ∈ B.atoms v) :
    B.Fits (Block.pi A).slots :=
  Cabinet.fits_pi fun i => (B.atom (a i)).fits

theorem pi_size {v} {A : ι → P.Question v} (a : ∀ i, A i ∈ B.atoms v) :
    (Block.pi A).slots.size ≤ Fintype.card ι * P.s.M^5 := by
  rw [Block.slots_pi,SlotList.size_pi]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (B.atom (a i)).size)).trans (by simp)

end Book

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_RankCircuits_Sharp_Protocols_World -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open NumberField
open scoped TensorProduct

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {S : Scene} {p : Nat.Primes} {α : Type}
variable (w : World S p α) (F : Frame S) (U : Set F.M)

lemma oe_signal_eq_sum [Fintype α] [DecidableEq α] (f : α → 𝓞 K) :
    w.M.oe F U (w.signal f) = ∑ a, w.proj F U (Pi.single a 1) ⊗ₜ f a := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  apply Over.ext b
  intro i
  rw [w.M.coord_oe, w.coord_signal, map_sum]
  change w.proj F U _ = _
  simp only [Over.coord_tmul, ← zsmul_eq_mul, mul_comm _ (Int.cast _), ← map_zsmul]
  rw [← map_sum]
  congr 1
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

lemma oe_signal_mul_const [Finite α] (f : α → 𝓞 K) (c : 𝓞 K) :
    w.M.oe F U (w.signal fun a => f a * c)
      = w.M.oe F U (w.signal f) * Over.ofR _ c := by
  classical
  have := Fintype.ofFinite α
  rw [oe_signal_eq_sum, oe_signal_eq_sum, Finset.sum_mul]
  simp [Over.ofR_apply]

variable {w F U} {v : FinEmb K p} {n : ℕ} {f g : α → 𝓞 K}

lemma Tag.mul_const [Finite α] (hf : w.Tag F U v n f) (c : 𝓞 K) :
    w.Tag F U v n (fun a => f a * c) := by
  rw [Tag, oe_signal_mul_const]
  exact Ideal.mul_mem_right _ _ hf

lemma Tag.add (hf : w.Tag F U v n f) (hg : w.Tag F U v n g) :
    w.Tag F U v n (f+g) := by
  rw [Tag, map_add, map_add]
  exact Ideal.add_mem _ hf hg

lemma Tag.sub (hf : w.Tag F U v n f) (hg : w.Tag F U v n g) :
    w.Tag F U v n (f-g) := by
  rw [Tag, map_sub, map_sub]
  exact Ideal.sub_mem _ hf hg

lemma Tag.map [Finite α] (hf : w.Tag F U v n f)
    (ι : K →+* L) (v' : FinEmb L p) (hv : v'.comp ι = v) :
    w.Tag F U v' n (RingOfIntegers.mapRingHom ι ∘ f) := by
  subst v
  let R := W p w.M.A
  let j := RingOfIntegers.mapRingHom ι
  let φ : Over K R →+* Over L R :=
    Over.lift (Over.ofL L) ((Over.ofR _).comp j)
  have tmul (x : R) (a) : φ (x ⊗ₜ a) = x ⊗ₜ j a := by
    dsimp only [φ]
    rw [Over.lift_tmul, RingHom.comp_apply, Over.ofL_mul_ofR]
  have eval (x) : W.branchEval v' 0 (φ x) = W.branchEval (v'.comp ι) 0 x := by
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul => rw [tmul, W.branchEval_tmul, W.branchEval_tmul]; rfl
  have br : (W.branch (v'.comp ι) 0).map φ ≤ W.branch v' 0 :=
    Ideal.map_le_iff_le_comap.mpr (fun x hx => (eval x).trans hx)
  have hφ : w.M.oe F U (w.signal (j ∘ f)) = φ (w.M.oe F U (w.signal f)) := by
    classical
    have := Fintype.ofFinite α
    simp only [oe_signal_eq_sum, map_sum, tmul, Function.comp_apply]
  rw [Tag, hφ]
  apply Ideal.pow_right_mono br
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hf

end OAI.NumberTheory.RankCircuits.Spectrum.World
end
end
end

/- OAI_NumberTheory_RankCircuits_Sharp_Batch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum DeskTheory Module Real
open scoped NumberField

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
         {S : Scene} {P : Setup F S}

/-- Tag in power `m` on `b`, in coefficient field `K` with a named color/embedding. -/
def PowerTag (ι : K →+* F) (b : Band) (m : ℕ)
    {α : Type} (d : Desk P α) (f : α → 𝓞 K) : Prop :=
  ∀ (v : FinPlace F) (G : Frame S) (j : Band), j.Inside b →
    (d.world v).Tag G (G.slab j) (v.2.comp ι) m f

/-- A packet (desk on an alphabet coded by integral letters) on a
finite nonempty lane set. -/
structure Batch (P : Setup F S) (K : Type) [Field K] where
  α : Type
  desk : Desk P α
  I : Type
  [lanes : Fintype I]
  [lanes_ne : Nonempty I]
  signal : α → I → 𝓞 K
  inj : Function.Injective signal

namespace Batch
instance (x : Batch P K) : Fintype x.I := x.lanes
instance (x : Batch P K) : Nonempty x.I := x.lanes_ne

variable (x : Batch P K)

/-- Number of lanes. -/
def N : ℝ := Fintype.card x.I

omit [NumberField K] in
lemma N_pos : 0 < x.N := by unfold N; positivity

/-- Height per lane. -/
def h : ℝ := x.desk.ht / x.N
/-- Entropy per lane. -/
def e : ℝ := x.desk.e / x.N

/-- Tag on every lane. -/
def Tagged (ι : K →+* F) (b : Band) (m : ℕ) : Prop :=
  ∀ i, PowerTag ι b m x.desk fun a => x.signal a i

/-- In the real-coordinate cube of side exp(w), centered at zero. -/
def Cube (w : ℝ) : Prop :=
  ∀ a i (σ : Arch K), |har σ (x.signal a i)| ≤ exp w / 2

/-- Price excess: height minus volume term prepaid at the harvest rate. -/
def excess (b : Band) (m : ℕ) : ℝ :=
  x.h - ((m : ℝ) * b.mu / finrank ℚ K) * x.e

end Batch
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_SKU -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open DeskTheory Spectrum
open scoped NumberField

/-- One law of a SKU: the specified linear form has a power tag. -/
structure Stripe (K A : Type) [Field K] where
  form : (A → ℤ) →+ 𝓞 K
  emb : K →+* K
  band : Band
  m : ℕ

/-- Width (raw log absolute bound) and arbitrary set of spectral law commitments. -/
structure SKU (K A : Type) [Field K] where
  width : A → ℝ
  stripes : Set (Stripe K A)

namespace SKU

variable {K A α : Type} [Field K]

/-- Which frequencies are tagged after a logarithmic trim from below. -/
def In (c : Stripe K A) (trim : ℝ) (j : Band) : Prop :=
  c.band.a * Real.exp trim < j.a ∧ j.b < c.band.b

/-- Letter array within given range (extra log side length w). -/
def Short (T : SKU K A) (w : ℝ) (x : A → ℤ) : Prop :=
  ∀ a, |(x a : ℝ)| ≤ Real.exp (T.width a + w)

variable [NumberField K] {S : Scene} {P : Setup K S}

/-- World tag. -/
def TrueAt (T : SKU K A) (trim : ℝ) (v : FinPlace K)
    (w : World S v.1 α) (x : α → A → ℤ) : Prop :=
  ∀ c ∈ T.stripes, ∀ (G : Frame S) (j : Band), In c trim j →
    w.Tag G (G.slab j) (v.2.comp c.emb) c.m (c.form ∘ x)

def TrueOn (T : SKU K A) (trim : ℝ) (d : Desk P α) (x : α → A → ℤ) : Prop :=
  ∀ v, T.TrueAt trim v (d.world v) x

/-- A single SKU signal on a desk. -/
def Fit (T : SKU K A) (w trim : ℝ) (d : Desk P α) (x : α → A → ℤ) : Prop :=
  (∀ y, T.Short w (x y)) ∧ T.TrueOn trim d x

/-- Global SKU capability: some sharded desk, height and entropy
bounds in raw units **per shard**. -/
def Supply (T : SKU K A) (P : Setup K S) (h e : ℝ) : Prop :=
  ∃ (I α : Type) (_ : Fintype I) (_ : Nonempty I) (d : Desk P α) (x : α → I → A → ℤ),
    d.ht ≤ h * Nat.card I ∧
    e * Nat.card I ≤ d.e ∧
    Function.Injective x ∧
    ∀ i, T.Fit 0 0 d (fun y => x y i)

lemma trueOn_zero (T : SKU K A) (d : Desk P α) (x : α → A → ℤ) :
    T.TrueOn 0 d x ↔
      ∀ c ∈ T.stripes, Sharp.PowerTag c.emb c.band c.m d (c.form ∘ x) := by
  simp only [TrueOn, TrueAt, In, Real.exp_zero, mul_one, Sharp.PowerTag, Band.Inside]
  exact ⟨fun h c hc v => h v c hc, fun h v c hc => h c hc v⟩

end SKU
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Shade -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

open Spectrum
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K]
  {P : Setup K S} {α : Type}

/-- Spectral requirements on an integer letter at a station. -/
def Lit (a : Chart S ι) (k : Sector ι) (T : SKU K A) (trim : ℝ)
    (d : Desk P α) (x : α → A → ℤ) : Prop :=
  T.TrueOn trim d x ∧ ∀ i, Haze a k d (fun u => x u i)

/-- Raw tag with an interior fog correction. -/
structure Wash (a : Chart S ι) (k : Sector ι) (T : SKU K A) (trim : ℝ)
    (d : Desk P α) (x fog : α → A → ℤ) : Prop where
  haze (i : A) : Haze a k d (fun u => x u i)
  dyed (v : FinPlace K) (c : Stripe K A) (mc : c ∈ T.stripes)
      (j : Band) (ij : SKU.In c trim j)
      (U : Set (Space ι)) (cell : IsCell U) (band : U ⊆ (frame a).slab j) :
    ((∀ q ∈ U, mom ι q ∈ k.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ (x+fog))) ∧
    ((∀ q ∈ U, mom ι q ∉ k.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x))

def Fits (T : SKU K A) (side : ℝ) (x : α → A → ℤ) : Prop :=
  ∀ u i, |(x u i : ℝ)| ≤ side * Real.exp (T.width i)

abbrev castLetter (m : ℕ) (x : α → A → ℤ) : α → A → ZMod m :=
  fun u i => x u i

/-- A clear input letter on the universal stock. -/
structure Clear (k : Sector ι) (T : SKU E.K A) (trim side : ℝ)
    (x : E.Ω → A → ℤ) : Prop where
  lit : ∀ᶠ c in E.lex.charts, Lit E.a k T trim c.gallery (x ∘ c.emb)
  typed : Typed k x
  fits : Fits T side x

/-- A fog-certified integral output and its connection to the ideal signal. -/
structure Shade (τ : E.lex.Trace) (X : Exact E.Ω) (k : Sector ι)
    (T : SKU E.K A) (trim side fee : ℝ)
    (ideal : E.Ω → A → ZMod m) (x fog : E.Ω → A → ℤ) : Prop where
  typed : Typed k x
  fits : Fits T side x
  colorful : Colorful fog
  live : τ.Live X x
  ghost : τ.Live X fog
  price : τ.H X fog ≤ fee
  wash : ∀ᶠ c in E.lex.charts, Wash E.a k T trim c.gallery (x ∘ c.emb) (fog ∘ c.emb)
  tracks (i : A) : Agree
      (fun u => ideal u i - castLetter m x u i)
      (proj k (fun u => castLetter m fog u i))

def Shaded (τ : E.lex.Trace) (X : Exact E.Ω) (k : Sector ι)
    (T : SKU E.K A) (trim side fee : ℝ)
    (ideal : E.Ω → A → ZMod m) : Prop :=
  ∃ x fog, Shade τ X k T trim side fee ideal x fog

/-- Integral source of a product. -/
structure Flake (k : Sector ι) (y : E.Ω → ℤ) : Prop where
  haze : ∀ᶠ c in E.lex.charts, Haze E.a k c.gallery (y ∘ c.emb)
  typed : Typed k y
  fits : fits y 1

abbrev stroke (z : Sector ι) (m : ℕ) [NeZero m]
    (x : E.Ω → A → ℤ) (y : E.Ω → ℤ) : E.Ω → A → ZMod m :=
  fun u i => proj z (fun v => (x v i : ZMod m) * (y v : ZMod m)) u

/-- Upper bound on vertical share of second input, closed sectors. -/
def Grazes (k l z : Sector ι) (b : ℝ) : Prop :=
  ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ z.cone → q none ≤ b * (p+q) none

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Wash -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

variable {T : SKU K A} {r : ℝ} {d : Desk P α} {d' : Desk P β}

lemma SKU.TrueOn.carry [WAPI] [IsGalois ℚ K] {x : α → A → ℤ} {y : β → A → ℤ}
    (h : T.TrueOn r d x) (j : d.Carries x d' y) :
    T.TrueOn r d' y :=
  fun v c m F b i => World.TagRules.carries_tag ((j.comp c.form) v)
    (F.slab_cell b) (slab_positive F Set.Subset.rfl).hBd (h v c m F b i)

lemma Haze.carry {x : α → ℤ} {y : β → ℤ}
    (h : Haze a k d x) (j : d.Carries x d' y) :
    Haze a k d' y :=
  fun v U c b g => (j v).zero (frame a) U c b Int.cast (h v U c b g)

variable {x s : α → A → ℤ} {y t : β → A → ℤ}

lemma Lit.carry [WAPI] [IsGalois ℚ K]
    (h : Lit a k T r d x) (j : d.Carries x d' y) :
    Lit a k T r d' y :=
  ⟨h.1.carry j, fun i => (h.2 i).carry (j.comp fun _f => _f i)⟩

omit [NumberField K] in
lemma SKU.In.mono {c : Stripe K A} {b : Band} {r'} (h : In c r b) (e : r' ≤ r) :
    In c r' b :=
  ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) c.band.pos.le).trans_lt h.1,h.2⟩

lemma Lit.mono {r'} (h : Lit a k T r d x) (e : r ≤ r') :
    Lit a k T r' d x :=
  ⟨fun v c m F b i => h.1 v c m F b (i.mono e), h.2⟩

lemma Lit.wash [PrismAPI] [IsGalois ℚ K]
    (h : Lit a k T r d x) : Wash a k T r d x 0 := by
  refine ⟨h.2,?_⟩
  intro v c m b i U cell u
  have p := (h.1 v c m (frame a) b i).subcell ((frame a).slab_cell _) cell u
  rw [add_zero]
  exact ⟨fun _ => p, fun _ => p⟩

namespace Wash

lemma mono {r'} (h : Wash a k T r d x s) (e : r ≤ r') :
    Wash a k T r' d x s :=
  ⟨h.haze,fun v c m b i => h.dyed v c m b (i.mono e)⟩

lemma carry [WAPI] [IsGalois ℚ K]
    (h : Wash a k T r d x s)
    (j : d.Carries (fun u => (x u,s u)) d' (fun u => (y u,t u))) :
    Wash a k T r d' y t := by
  refine ⟨fun i => (h.haze i).carry (j.comp fun z => z.1 i),?_⟩
  intro v c m b i U cell u
  obtain ⟨p,q⟩ := h.dyed v c m b i U cell u
  have hb := (slab_positive (frame a) u).hBd
  exact ⟨fun g => World.TagRules.carries_tag ((j.comp (fun z => c.form (z.1 + z.2))) v)
    cell hb (p g),fun g => World.TagRules.carries_tag ((j.comp (fun z => c.form z.1)) v)
    cell hb (q g)⟩

lemma lit (h : Wash a k T r d x s) (j : d.Vanish s) :
    Lit a k T r d x := by
  refine ⟨?_, h.haze⟩
  intro v c m F b i
  apply tag_slab _ (frame a)
  apply or_cone ((frame a).slab_cell b) k (slab_away _ _)
    (fun U => (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x))
  · exact fun _ _ _ _ h => tag_cut _ (frame a) h
  · intro U u cell f mf pos
    exact (h.dyed v c m b i U cell u).2 fun q n mem =>
      (pos q n).not_ge (Sector.facets_le mem f mf)
  · intro U u cell mem
    have tag := (h.dyed v c m b i U cell u).1 fun q n => interior_subset (mem q n)
    have e : c.form ∘ (x+s) = c.form ∘ x + c.form ∘ s := funext fun u => map_add _ _ _
    have z : (d.world v).M.oe (frame a) U ((d.world v).signal (c.form ∘ s)) = 0 := by
      let B := Module.Free.chooseBasis ℤ (𝓞 K)
      apply Over.ext B
      intro l
      erw [(d.world v).M.coord_oe,(d.world v).coord_signal,map_zero]
      exact j v (frame a) U cell (slab_positive (frame a) u)
        (fun y => (B.repr (c.form y) l : Ainf v.1))
    rw [e] at tag
    unfold World.Tag at tag
    erw [map_add,map_add,z,add_zero] at tag
    exact tag

end Wash

lemma Haze.sub {x y : α → ℤ} (h : Haze a k d x) (j : Haze a k d y) :
    Haze a k d (x - y) := by
  intro v U c b g
  rw [show (fun u => ((x - y) u : Ainf v.1)) = (fun u => (x u : Ainf v.1)) - (fun u => (y u : Ainf v.1))
    from funext fun _ => Int.cast_sub .., map_sub, h v U c b g, j v U c b g, sub_self]

lemma Haze.zero : Haze a k d 0 := by
  intro v U c b g
  rw [show (fun u => ((0 : α → ℤ) u : Ainf v.1)) = 0 from funext fun _ => Int.cast_zero,map_zero]

namespace Wash

variable {y t : α → A → ℤ}

lemma sub (h : Wash a k T r d x s) (j : Wash a k T r d y t) :
    Wash a k T r d (x-y) (s-t) := by
  refine ⟨fun i => (h.haze i).sub (j.haze i),?_⟩
  intro v c m b i U cell u
  obtain ⟨p,q⟩ := h.dyed v c m b i U cell u
  obtain ⟨p',q'⟩ := j.dyed v c m b i U cell u
  have e (x y : α → A → ℤ) : c.form ∘ (x-y) = c.form ∘ x - c.form ∘ y :=
    funext fun _ => map_sub _ _ _
  rw [sub_add_sub_comm, e,e]
  exact ⟨fun g => (p g).sub (p' g),fun g => (q g).sub (q' g)⟩

lemma zero : Wash a k T r d 0 0 := by
  refine ⟨fun i => Haze.zero,?_⟩
  intro v c m b i U cell u
  rw [add_zero, show c.form ∘ (0 : α → A → ℤ) = 0 from funext fun _ => map_zero _]
  simp [World.Tag]

lemma neg (h : Wash a k T r d x s) :
    Wash a k T r d (-x) (-s) := by
  simpa using zero.sub h

lemma add (h : Wash a k T r d x s) (j : Wash a k T r d y t) :
    Wash a k T r d (x+y) (s+t) := by
  simpa using h.sub j.neg

end Wash

open LEX

lemma tint_lit [WAPI] {E : Studio ι} [IsGalois ℚ E.K]
    {T : SKU E.K A} {c : E.lex.Chart} {f : E.Ω → α} {g : E.Ω → β} {d : DeskTheory.Proof.Station E.C α}
    (h : c.Tints f g d)
    (x : α → A → ℤ) (s : β → A → ℤ)
    (j : Wash E.a k T r c.gallery (x ∘ f ∘ c.emb) (s ∘ g ∘ c.emb)) :
    Lit E.a k T r (E.kit.box d) x := by
  obtain ⟨u,p,q,n⟩ := h
  have w : Wash E.a k T r (E.kit.box u) (fun b => x b.val.1) (fun b => s b.val.2) :=
    j.carry (p.comp fun b => (x b.val.1, s b.val.2))
  exact (w.lit (fun v F U c b l => q v F U c b (l ∘ s))).carry (n.comp x)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Trim -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open scoped Pointwise RealInnerProductSpace
open Set

section
variable {l z : Sector ι} {j i : Band} {δ : ℝ}

/-- What we need from a slab choice. -/
structure Shim (δ : ℝ) (i j : Band) : Prop where
  ok : δ ≤ 1
  lo : i.a < (1-δ) * j.a
  hi : j.b < i.b

private def cap (k : Sector ι) (r : ℝ) := {p ∈ k.cone | p none ≤ r}

private lemma zero_cap {r : ℝ} (h : 0 ≤ r) : (0 : Mom ι) ∈ cap k r :=
  ⟨Sector.cone_faces.mpr (by simp), h⟩

private lemma cap_convex (k : Sector ι) (r : ℝ) : Convex ℝ (cap k r) :=
  k.cone_convex.inter (convex_halfSpace_le (coord none).isLinear _)

private lemma separate (h : Grazes k l z δ) (s : Shim δ i j) :
    ∃ (f : Face ι) (u v : ℝ),
      (∀ p ∈ cap k i.a, f p < u) ∧ (∀ p ∈ cap l i.b, f p < v) ∧
      ∀ p ∈ z.cone, j.a ≤ p none → u+v < f p := by
  let D := {p ∈ z.cone | j.a ≤ p none}
  have d : Disjoint (cap k i.a + cap l i.b) D := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,q,hq,rfl⟩ ⟨r,m⟩
    apply lt_irrefl i.a
    calc i.a < (1-δ) * (p+q) none := s.lo.trans_le (by gcongr; exact sub_nonneg.mpr s.ok)

         _ ≤ p none := by
           rw [sub_mul, one_mul, sub_le_iff_le_add]
           exact add_le_add le_rfl (h p hp.1 q hq.1 r)
         _ ≤ i.a := hp.2
  obtain ⟨f,u,v,low,m,high⟩ := geometric_hahn_banach_compact_closed
    ((cap_convex k _).add (cap_convex l _))
    ((k.cone_slice_compact _).add (l.cone_slice_compact _))
    (z.cone_convex.inter (convex_halfSpace_ge (coord none).isLinear _))
    (z.cone_closed.inter (isClosed_le continuous_const (coord none).continuous))
    d
  obtain ⟨p,hp,hmax⟩ := (k.cone_slice_compact i.a).exists_isMaxOn
    ⟨0,zero_cap i.pos.le⟩ f.continuous.continuousOn
  refine ⟨f, f p + (v-u), u - f p, fun q h => (hmax h).trans_lt (by linarith),
    fun q h => ?_, fun q h l => ?_⟩
  · specialize low (p+q) ⟨_,hp,_,h,rfl⟩
    rw [map_add] at low
    linarith
  specialize high q ⟨h,l⟩
  linarith
end

abbrev sig (w : World S p α) (x : α → ℤ) := w.x.wval (fun u => (x u : Ainf p))

variable {w : World S p α} {x y : α → ℤ} {l z : Sector ι} {j i : Band} {δ : ℝ}
variable {U : Set (Space ι)}

-- Explicit constructor of frame for Space reducibility

private lemma bound_pos {b : ℝ} (hb : 0 < b) {f : Face ι} {r : ℝ}
    (low : ∀ q ∈ cap k b, f q < r) :
    0 < r := by simpa using low _ (zero_cap hb.le)

/-- After truncating horizontally we may also restrict by any halfspace
strictly containing the resulting cone cap. -/
private lemma truncate_half (hw : w.Forward) (hx : HazeAt a k w x)
    {b : ℝ} (hb : 0 < b) {f : Face ι} {r : ℝ}
    (low : ∀ q ∈ cap k b, f q < r) :
    (w.M.wact.e (Frame.mk _ a)) (half (dual ι f) r) ((w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).below b) (sig w x)) =
      (w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).below b) (sig w x) := by
  have rp := bound_pos hb low
  by_cases nz : dual ι f = 0
  · rw [nz, show half 0 r = (univ : Set (Space ι)) by ext; simp [rp], Action.univ]
  rw [show (w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).below b) (sig w x) = (w.M.wact.e (Frame.mk _ a)) (strip (-1) b) (sig w x) from by
    change _ = (w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).above (-1) ∩ ((Frame.mk _ a)).below b) _
    rw [inter_comm, ← Action.inter _ _ (((Frame.mk _ a)).below_cell hb.ne')
      (((Frame.mk _ a)).above_cell (by norm_num)), hw.wval (Frame.mk _ a) _ _ (by norm_num)]]
  have cut : IsCut (strip (-1) b) (dual ι f) r :=
    ⟨Frame.strip_cell (Frame.mk _ a) (by norm_num) hb.ne', nz, fun _ => rp.ne'⟩
  rw [Action.inter _ _ (isCell_half _ rp.ne') cut.cell, inter_comm]
  conv_rhs => rw [← w.M.wact.cut (Frame.mk _ a) cut]
  apply (add_eq_left.mpr _).symm
  apply hx _ cut.flip.left ⟨_,_,inter_subset_left⟩
  intro q h c
  have qb : mom ι q none ≤ b := by
    apply (isClosed_le ((continuous_apply none).comp (mom ι).continuous) continuous_const).closure_subset_iff.mpr
      _ h
    intro _ m
    exact m.1.2.le
  apply (low _ ⟨c,qb⟩).not_ge
  apply (isClosed_le continuous_const (f.continuous.comp (mom ι).continuous)).closure_subset_iff.mpr
    _ h
  intro q m
  change r ≤ f (mom ι q)
  rw [← dual_inner]
  exact le_of_lt (by simpa only [mem_half,inner_neg_left,neg_lt_neg_iff] using m.2)

lemma trim_signal (hw : w.Forward)
    (hx : HazeAt a k w x) (hy : HazeAt a l w y)
    (h : Grazes k l z δ) (s : Shim δ i j)
    (cell : IsCell U) (band : U ⊆ ((Frame.mk _ a)).slab j)
    (inCone : ∀ q ∈ U, mom ι q ∈ z.cone) :
    (w.M.wact.e (Frame.mk _ a)) U (sig w x * sig w y) =
      (w.M.wact.e (Frame.mk _ a)) U ((w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).slab i) (sig w x) * sig w y) := by
  have jp := j.pos.trans j.lt
  have ip := i.pos.trans i.lt
  have ub : U ⊆ ((Frame.mk _ a)).below j.b := fun _ m => (band m).2
  rw [← Action.trunc_left (hw.wval _ _) cell jp ub s.hi]
  rw [← Action.hcut _ _ (((Frame.mk _ a)).below_cell ip.ne') i.pos.ne',
      inter_eq_right.mpr (show ((Frame.mk _ a)).below i.a ⊆ ((Frame.mk _ a)).below i.b
        from fun q h => (show q.fst < i.a from h).trans i.lt), inter_comm, add_mul,map_add]
  apply add_eq_right.mpr
  rw [mul_comm, ← Action.trunc_left ((hw.wval _ _).project (((Frame.mk _ a)).below_cell i.pos.ne'))
    cell jp ub s.hi, mul_comm]
  obtain ⟨f,u,v,lo,hi,gt⟩ := separate h s
  have up := bound_pos i.pos lo
  have vp := bound_pos ip hi
  have cell' := isCell_half (dual ι f) (add_pos up vp).ne'
  apply Action.disjoint_range _ _ cell cell'
  · rw [Set.disjoint_left]
    intro q m
    rw [mem_half,dual_inner]
    exact (gt _ (inCone q m) (band m).1.le).asymm
  · refine Action.mul _ _ (isCell_half (dual ι f) up.ne') (isCell_half (dual ι f) vp.ne')
      cell' ?_ (truncate_half hw hx i.pos lo) (truncate_half hw hy ip hi)
    rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [mem_half, inner_add_right]
    exact add_lt_add hp hq

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Pmix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

variable {w : World S p α} {U : Set (Space ι)}
variable {F : Frame S}

abbrev iproj (w : World S p α) (F : Frame S) (U : Set F.M)
    (x : α → ℤ) := w.proj F U (fun u => (x u : Ainf p))

def Bare (w : World S p α) (F : Frame S) (U : Set F.M) (x : α → ℤ) : Prop :=
  iproj w F U x = 0

lemma bare_zero {U : Set F.M} : Bare w F U 0 := by
  unfold Bare iproj
  rw [show (fun u => ((0 : α → ℤ) u : Ainf p)) = 0 from funext fun _ => Int.cast_zero,map_zero]

lemma Bare.sub {U : Set F.M} {x y : α → ℤ}
    (h : Bare w F U x) (j : Bare w F U y) :
    Bare w F U (x-y) := by
  unfold Bare iproj at *
  rw [show (fun u => ((x-y) u : Ainf p)) = (fun u => (x u : Ainf p)) - (fun u => (y u : Ainf p))
    from funext fun _ => Int.cast_sub .., map_sub,h,j,sub_self]

lemma bare_form {U : Set F.M} [Finite A] {x : α → A → ℤ}
    (h : ∀ i, Bare w F U (fun u => x u i)) (φ : (A → ℤ) →+ ℤ) :
    Bare w F U (φ ∘ x) := by
  classical
  let := Fintype.ofFinite A
  have e : φ ∘ x = ∑ i : A, φ (Pi.single i 1) • (fun u => x u i) := by
    funext u
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply]
    calc φ (x u) = φ (∑ i : A, x u i • Pi.single i 1) := by
                      congr 1; ext; simp [Pi.single_apply]
         _ = _ := by simp only [map_sum,map_zsmul,smul_eq_mul,mul_comm]
  let M : AddSubgroup (α → ℤ) := {
    carrier := {x | Bare w F U x}
    zero_mem' := bare_zero
    , add_mem' := fun {x y} hx hy => by simpa using Bare.sub hx (Bare.sub bare_zero hy)
    neg_mem' := fun {x} hx => by simpa using Bare.sub bare_zero hx }
  rw [e]
  exact M.sum_mem (fun i _ => M.zsmul_mem (h i) _)

lemma haze_form [Finite A] {x : α → A → ℤ}
    (h : ∀ i, HazeAt a k w (fun u => x u i)) (φ : (A → ℤ) →+ ℤ) :
    HazeAt a k w (φ ∘ x) :=
  fun U c b g => bare_form (fun i => h i U c b g) φ

lemma bare_form_oe {U : Set F.M} [Finite A] {x : α → A → ℤ}
    (h : ∀ i, Bare w F U (fun u => x u i)) (φ : (A → ℤ) →+ 𝓞 K) :
    w.M.oe F U (w.signal (φ ∘ x)) = 0 := by
  let B := Module.Free.chooseBasis ℤ (𝓞 K)
  apply Over.ext B
  intro i
  rw [Model.coord_oe,World.coord_signal,map_zero]
  exact bare_form h ((B.coord i).toAddMonoidHom.comp φ)

variable [IsGalois ℚ K] [PrismAPI]

-- As in `Tag.subcell` in OAI.NumberTheory.RankCircuits.W.Tag.
lemma oe_branch {v : FinEmb K p} {n}
    {M : Model S (Cp p)} {x : Over K (W p M.A)}
    (h : x ∈ W.branch v 0 ^ n) (U : Set F.M) :
    M.oe F U x ∈ W.branch v 0 ^ n := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  let j : WPrism.Shift 0 := ⟨0,le_rfl⟩
  obtain ⟨z,hz⟩ := (P.mem_branch_self j n _).mp h
  apply (P.mem_branch_self j n _).mpr
  rw [hz, ← map_pow, P.overMap_eq, M.oe_scalar_mul]
  exact dvd_mul_right _ _

variable {x : α → A → ℤ} {y : α → ℤ} {l z : Sector ι} {δ : ℝ} {j : Band}

/-- Product by scalar integer signal. -/
abbrev mix (x : α → A → ℤ) (y : α → ℤ) := fun u i => x u i * y u

lemma pmix [Finite A] {φ : (A → ℤ) →+ 𝓞 K} {v : FinEmb K p} {n} {i : Band}
    (hw : w.Forward)
    (hx : ∀ d, HazeAt a k w (fun u => x u d)) (hy : HazeAt a l w y)
    (tx : w.Tag (frame a) ((frame a).slab i) v n (φ ∘ x))
    (h : Grazes k l z δ) (s : Shim δ i j)
    (cell : IsCell U) (band : U ⊆ (frame a).slab j)
    (inCone : ∀ q ∈ U, mom ι q ∈ z.cone) :
    w.Tag (frame a) U v n (φ ∘ mix x y) := by
  unfold World.Tag
  have e : w.M.oe (frame a) U (w.signal (φ ∘ mix x y)) =
      w.M.oe (frame a) U (Over.ofL K (sig w y) *
        w.M.oe (frame a) ((frame a).slab i) (w.signal (φ ∘ x))) := by
    let B := Module.Free.chooseBasis ℤ (𝓞 K)
    apply Over.ext B
    intro d
    erw [Model.coord_oe,World.coord_signal,Model.coord_oe,
      Over.coord_ofL_mul,Model.coord_oe,World.coord_signal]
    let f := (B.coord d).toAddMonoidHom.comp φ
    change w.M.wact.e (frame a) U (sig w (f ∘ mix x y)) = _
    rw [mul_comm, show sig w (f ∘ mix x y) = sig w (f ∘ x) * sig w y from ?_]
    · exact trim_signal hw (haze_form hx f) hy h s cell band inCone
    unfold sig
    rw [← map_mul]
    apply congrArg
    funext u
    rw [Pi.mul_apply,Function.comp_apply, show mix x y u = y u • x u by ext d; simp [mix,mul_comm],
        map_zsmul, smul_eq_mul, Int.cast_mul,mul_comm,Function.comp_apply]
  rw [e]
  exact oe_branch (Ideal.mul_mem_left _ _ tx) _

omit [NumberField K] [IsGalois ℚ K] [PrismAPI] in
lemma shim_inside {c : Stripe K A} {r : ℝ}
    (ij : SKU.In c (r+2*δ) j) (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    ∃ i, SKU.In c r i ∧ Shim δ i j := by
  have e : 1 ≤ (1-δ)*Real.exp (2*δ) := calc
    1 ≤ (1-δ)*(2*δ+1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  have m := mul_pos c.band.pos (Real.exp_pos r)
  have l : c.band.a * Real.exp r < (1-δ)*j.a := calc
    _ ≤ (c.band.a * Real.exp r)*((1-δ)*Real.exp (2*δ)) := le_mul_of_one_le_right m.le e
    _ = (1-δ)*(c.band.a * Real.exp (r+2*δ)) := by rw [Real.exp_add]; ring
    _ < _ := mul_lt_mul_of_pos_left ij.1 (by linarith)
  obtain ⟨a,u,v⟩ := exists_between l
  obtain ⟨b,p,q⟩ := exists_between ij.2
  have lt := v.trans ((mul_le_of_le_one_left j.pos.le (by linarith : 1-δ ≤ 1)).trans_lt (j.lt.trans p))
  exact ⟨⟨a,b,m.trans u,lt⟩, ⟨u,q⟩, ⟨by linarith,v,p⟩⟩

def Inky (a : Chart S ι) (z : Sector ι) (T : SKU K A) (trim : ℝ) (d : Desk P α)
    (x : α → A → ℤ) : Prop :=
  ∀ v, ∀ c ∈ T.stripes, ∀ j, SKU.In c trim j →
    ∀ U : Set (Space ι), IsCell U → U ⊆ (frame a).slab j →
    (∀ q ∈ U, mom ι q ∈ z.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x)

lemma pmix_inky [Finite A] {T : SKU K A} {r : ℝ} {d : Desk P α}
    (hw : ∀ v, (d.world v).Forward)
    (hx : Lit a k T r d x) (hy : Haze a l d y)
    (h : Grazes k l z δ) (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    Inky a z T (r+2*δ) d (mix x y) := by
  intro v c m j ij U cell band g
  obtain ⟨i,ii,s⟩ := shim_inside ij hn hs
  exact pmix (hw v) (fun u => hx.2 u v) (hy v) (hx.1 v c m _ i ii) h s cell band g

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Fresh -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open Set Filter
open scoped Topology Pointwise RealInnerProductSpace

variable {U : Set (Space ι)}

/-- Strict translate of the cone still impossible. -/
private lemma buffer (c : HBd U)
    (g : ∀ q ∈ closure U, mom ι q ∉ k.cone) :
    ∃ p ∈ interior k.cone, ∀ q ∈ U, mom ι q + p ∉ k.cone := by
  obtain ⟨m,b,h⟩ := c
  let C := {p ∈ k.cone | p none ≤ b+1}
  let D := (mom ι).symm ⁻¹' closure U
  have hc : IsClosed (C - D) := by
    rw [sub_eq_add_neg]
    exact (isClosed_closure.preimage (mom ι).symm.continuous).neg.add_left_of_isCompact
      (k.cone_slice_compact _)
  have ne : 0 ∉ C - D := by
    rintro ⟨p,hp,q,hq,e⟩
    obtain rfl := sub_eq_zero.mp e
    apply g _ hq
    simpa using hp.1
  obtain ⟨s,hs⟩ := k.solid
  have lim : Tendsto (fun t : ℝ => t • dir s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.smul (tendsto_const_nhds (x := dir s))) :
      Tendsto (fun t : ℝ => t • dir s) (𝓝[>] 0) (𝓝 ((0 : ℝ) • dir s)))
  obtain ⟨t,ht,p⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (lim.eventually (hc.isOpen_compl.mem_nhds ne))).exists
  refine ⟨_, Sector.smul_interior ht.1 ((Sector.dir_mem_interior_cone _).mpr hs),
    fun q hq hmem => p ⟨_,⟨hmem,?_⟩,mom ι q,?_, add_sub_cancel_left _ _⟩⟩
  · simpa using add_le_add (h hq).2.le ht.2
  · change _ ∈ _ ⁻¹' _
    rw [mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    exact subset_closure hq

lemma bare_cut (w : World S p α) (F : Frame S) {U : Set F.M} {l : F.M} {b : ℝ}
    (c : IsCut U l b) {x : α → ℤ}
    (L : Bare w F (U ∩ half l b) x) (R : Bare w F (U ∩ half (-l) (-b)) x) :
    Bare w F U x := by
  unfold Bare iproj at *
  rw [← proj_cut w F c,L,R,add_zero]

variable {d : Desk P α} {x : α → ℤ}

/-- Weak haze follows from the face walls, for any exact presentation of the cone. -/
lemma haze_walls (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p, p ∈ k.cone ↔ ∀ f ∈ N, f p ≤ 0)
    (wall : ∀ f ∈ N, d.Wall (frame a) (dual ι f) x) :
    Haze a k d x := by
  intro v U cell c g
  obtain ⟨p,hp,z⟩ := buffer c g
  have neg : ∀ f ∈ N, f p < 0 := by
    intro f mf
    have s : k.cone ⊆ f ⁻¹' Iic 0 := fun q mq => (exactly q).mp mq _ mf
    have t := interior_mono s hp
    rw [Wind.interior_half (by rintro rfl; contradiction)] at t
    exact t
  obtain ⟨b,hb,r⟩ : ∃ b > (0:ℝ), ∀ f ∈ N, b < -f p := by
    apply (eventually_mem_nhdsWithin.and _ : ∀ᶠ b in 𝓝[>] (0:ℝ), _).exists
    rw [eventually_all_finset]
    exact fun f mf => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr (neg f mf)))
  refine or_inside cell N b nz (fun _ => hb.ne') (fun V => Bare (d.world v) (frame a) V x)
    (fun _ _ _ _ cut => bare_cut _ _ cut) ?_ ?_
  · intro V s cv f mf m
    have lo : ∀ q ∈ V, b ≤ ⟪dual ι f, q⟫ := by
      intro q hq; rw [dual_inner]; exact (m q hq).le
    exact wall f mf v V cv (c.mono s) ⟨b,hb,lo⟩ Int.cast
  · intro V s cv m
    have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      z q (s hq) ((exactly _).mpr fun f mf => by
        rw [map_add]; linarith only [m q hq f mf,r f mf])
    subst V
    exact (d.world v).M.wact.empty (frame a) _

/-- Sharper confinement available on fresh pads. -/
def Crisp (a : Chart S ι) (k : Sector ι) (d : Desk P α) (x : α → ℤ) : Prop :=
  Haze a k d x ∧
    ∀ v, ∀ U : Set (Space ι), IsCell U → PosBand U →
      (∀ q ∈ U, mom ι q ∉ interior k.cone) →
        Bare (d.world v) (frame a) U x

lemma Crisp.carry {d' : Desk P β} {x' : β → ℤ}
    (h : Crisp a k d x) (j : d.Carries x d' x') : Crisp a k d' x' :=
  ⟨h.1.carry j, fun v U c b g => (j v).zero (frame a) U c b.hBd Int.cast (h.2 v U c b g)⟩

lemma Crisp.zero : Crisp a k d 0 :=
  ⟨Haze.zero,fun _ _ _ _ _ => bare_zero⟩

open DeskTheory.Proof

lemma crisp_fresh [WAPI] [Finite α] [Nonempty α] {C : Config.Costs S K} {L : Kit C}
    (est : Estate L) (a : Chart S ι) (k : Sector ι) (x : α → ℤ) :
    Crisp a k (L.box (sectorStation C a k α)) x := by
  constructor
  · have n (f : Face ι) (m : f ∈ k.faces) : dual ι f ∈ k.normals :=
      Finset.mem_image_of_mem _ m
    exact haze_walls k.faces k.zero_notMem_faces (fun _ => Sector.cone_faces)
      (fun _ m => (sectorWall a k α est _ (n _ m)).comp x)
  · intro v U c b g
    let w := (L.box (sectorStation C a k α)).world v
    refine or_cone c k b.zero_notMem (fun V => Bare w (frame a) V x)
      (fun _ _ _ _ cut => bare_cut _ _ cut) ?_ ?_
    · intro V s cv f mf m
      have n : dual ι f ∈ k.normals := Finset.mem_image_of_mem _ mf
      have pos : ∀ q ∈ V, 0 ≤ ⟪dual ι f,q⟫ := by
        intro q hq; rw [dual_inner]; exact (m q hq).le
      exact (sectorChamber a k α est).wall _ n v V cv (b.mono s) pos (fun u => x u)
    · intro V s cv m
      have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => g q (s hq) (m q hq)
      subst V
      exact w.M.wact.empty (frame a) _

variable {X Y : α → A → ℤ} {z : Sector ι} {T : SKU K A} {r : ℝ}

/-- Discarding outside shards preserves interior ink. -/
lemma Inky.discard [Finite A] (h : Inky a z T r d X)
    (j : ∀ i, Crisp a k d (fun u => Y u i))
    (out : ∀ q ∈ z.cone, q ∉ interior k.cone) :
    Inky a z T r d (X - Y) := by
  intro v c m b ij U cell band g
  rw [show c.form ∘ (X-Y) = c.form ∘ X - c.form ∘ Y from funext fun _ => map_sub _ _ _]
  apply (h v c m b ij U cell band g).sub
  have byCoord (i : A) :=
    (j i).2 v U cell (slab_positive (frame a) band) (fun q m => out _ (g q m))
  unfold World.Tag
  rw [bare_form_oe byCoord]
  exact Ideal.zero_mem _

lemma Inky.wash [Finite A] (h : Inky a z T r d (X+Y))
    (j : ∀ i, Crisp a z d (fun u => X u i)) :
    Wash a z T r d X Y := by
  refine ⟨fun i => (j i).1, fun v c m b ij U cell band =>
    ⟨h v c m b ij U cell band, fun g => ?_⟩⟩
  have byCoord (i : A) :=
    (j i).2 v U cell (slab_positive (frame a) band)
      (fun q m n => g q m (interior_subset n))
  unfold World.Tag
  rw [bare_form_oe byCoord]
  exact Ideal.zero_mem _

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Shaded -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {m : ℕ} [NeZero m]

open Spectrum

variable {τ : E.lex.Trace} {X : Exact E.Ω}

lemma fee_add [Add A] (g : τ.Good X) {x y : E.Ω → A}
    (h : τ.Live X x) (j : τ.Live X y) :
    τ.H X (x+y) ≤ τ.H X x + τ.H X y :=
  (g.H_mono (h.pair j) (fun _ _ => congrArg (fun z : A × A => z.1 + z.2))).trans (g.H_pair h j)

lemma live_const {x : E.Ω → A} (e : ∀ u v, x u = x v) : τ.Live X x :=
  .le (Flow.Test.exact_le.mpr fun _ _ _ => e _ _)

variable {T : SKU E.K A} {r r' s s' b b' : ℝ}
    {x y u v : E.Ω → A → ℤ}
    {f g : E.Ω → A → ZMod m}

lemma Clear.mono (h : Clear k T r s x) (hr : r ≤ r') (hs : s ≤ s') :
    Clear k T r' s' x where
  lit := h.lit.mono fun _ m => m.mono hr
  typed := h.typed
  fits u i := (h.fits u i).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)

namespace Shade

lemma mono (h : Shade τ X k T r s b f x u)
    (hr : r ≤ r') (hs : s ≤ s') (hb : b ≤ b') :
    Shade τ X k T r' s' b' f x u :=
  { h with
    fits := fun u i => (h.fits u i).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
    wash := h.wash.mono fun _ m => m.mono hr
    price := h.price.trans hb }

lemma ghost_color (h : Shade τ X k T r s b f x u) (i : A) :
    Colorful (fun t => castLetter m u t i) :=
  h.colorful.map fun z => (z i : ZMod m)

lemma diff_holds [Finite A]
    (h : Shade τ X k T r s b f x u)
    {R : Realm E} {p} (e : R.Holds u p) :
    R.Holds (f - castLetter _ x) p :=
  Realm.Holds.pi fun i => (h.tracks i).symm.holds (proj_holds k (h.ghost_color i)
    (e.map fun z => (z i : ZMod m)))

lemma zero (good : τ.Good X) :
    Shade τ X k T r 0 0 (0 : E.Ω → A → ZMod m) 0 0 where
  typed := .zero
  fits _ _ := by simp
  colorful := .zero
  live := live_const fun _ _ => rfl
  ghost := live_const fun _ _ => rfl
  price := (good.H_zero fun _ _ => rfl).le
  wash := .of_forall fun _ => Wash.zero
  tracks i := by
    simp only [castLetter,Pi.zero_apply,Int.cast_zero,sub_zero]
    exact (agree_zero.mpr (proj_black (x := (0 : E.Ω → ZMod m)) k .zero .zero)).symm

lemma neg (h : Shade τ X k T r s b f x u)
    (good : τ.Good X) :
    Shade τ X k T r s b (-f) (-x) (-u) where
  typed := h.typed.neg
  fits z i := by simpa using h.fits z i
  colorful := h.colorful.neg
  live := h.live.map (-·)
  ghost := h.ghost.map (-·)
  price := (good.H_mono h.ghost (fun _ _ => congrArg (-·))).trans h.price
  wash := h.wash.mono fun _ m => m.neg
  tracks i := by
    simp only [castLetter,Pi.neg_apply,Int.cast_neg,show ∀ x y : ZMod m, -x - -y = -(x-y) from fun _ _ => by abel]
    exact (h.tracks i).neg.trans (proj_neg _ (h.ghost_color i)).symm

lemma add (h : Shade τ X k T r s b f x u)
    (j : Shade τ X k T r s' b' g y v)
    (good : τ.Good X) :
    Shade τ X k T r (s+s') (b+b') (f+g) (x+y) (u+v) where
  typed := h.typed.add j.typed
  fits z i := by
    simp only [Pi.add_apply,Int.cast_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.fits z i) (j.fits z i))
  colorful := h.colorful.add j.colorful
  live := h.live.map₂ j.live (·+·)
  ghost := h.ghost.map₂ j.ghost (·+·)
  price := (fee_add good h.ghost j.ghost).trans (add_le_add h.price j.price)
  wash := (h.wash.and j.wash).mono fun _ m => m.1.add m.2
  tracks i := by
    simp only [castLetter,Pi.add_apply,Int.cast_add,← sub_add_sub_comm]
    exact ((h.tracks i).add (j.tracks i)).trans (proj_add _ (h.ghost_color i) (j.ghost_color i)).symm

end Shade

lemma Clear.shade [PrismAPI] [IsGalois ℚ E.K]
    (h : Clear k T r s x) (good : τ.Good X) (l : τ.Live X x) :
    Shade τ X k T r s 0 (castLetter m x) x 0 where
  typed := h.typed
  fits := h.fits
  colorful := .zero
  live := l
  ghost := live_const fun _ _ => rfl
  price := (good.H_zero fun _ _ => rfl).le
  wash := h.lit.mono fun _ q => q.wash
  tracks i := by
    simp only [castLetter,Pi.zero_apply,Int.cast_zero,sub_self]
    exact (agree_zero.mpr (proj_black (x := (0 : E.Ω → ZMod m)) k .zero .zero)).symm

namespace Shaded

lemma mono (h : Shaded τ X k T r s b f)
    (hr : r ≤ r') (hs : s ≤ s') (hb : b ≤ b') :
    Shaded τ X k T r' s' b' f := by
  obtain ⟨_,_,a⟩ := h; exact ⟨_,_,a.mono hr hs hb⟩

lemma zero (good : τ.Good X) :
    Shaded τ X k T r 0 0 (0 : E.Ω → A → ZMod m) :=
  ⟨_,_,Shade.zero good⟩

lemma neg (h : Shaded τ X k T r s b f) (good : τ.Good X) :
    Shaded τ X k T r s b (-f) := by
  obtain ⟨_,_,a⟩ := h; exact ⟨_,_,a.neg good⟩

lemma add (h : Shaded τ X k T r s b f)
    (j : Shaded τ X k T r s' b' g) (good : τ.Good X) :
    Shaded τ X k T r (s+s') (b+b') (f+g) := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,c⟩ := j
  exact ⟨_,_,a.add c good⟩

lemma sum {I : Type*} (good : τ.Good X) (w : Finset I)
    (s b : I → ℝ) (f : I → E.Ω → A → ZMod m)
    (h : ∀ i ∈ w, Shaded τ X k T r (s i) (b i) (f i)) :
    Shaded τ X k T r (∑ i ∈ w, s i) (∑ i ∈ w, b i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa using zero good
  | @insert i w n ih =>
    simp only [Finset.sum_insert n]
    exact (h _ (by simp)).add (ih fun _ a => h _ (Finset.mem_insert_of_mem a)) good

lemma finsum {I : Type*} [Finite I] (good : τ.Good X)
    (f : I → E.Ω → A → ZMod m)
    (h : ∀ i, Shaded τ X k T r s b (f i)) :
    Shaded τ X k T r (Nat.card I * s) (Nat.card I * b) (∑ᶠ i, f i) := by
  have := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  simpa using sum good Finset.univ (fun _ => s) (fun _ => b) f (fun i _ => h i)

end Shaded

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Mask_Wall -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open DeskTheory.Proof Config Set

variable {C : Costs S K} {L : Kit C}

lemma hue_walls {x : Station C α} {f : α → A}
    (N : Finset (Face ι))
    (exactly : ∀ p, (∀ r ∈ N, r p ≤ 0) → p ∈ k.cone)
    (ray : ∀ r ∈ N, solo x a f r = 0) :
    Hue a x k f := by
  intro q low
  apply le_antisymm _ (solo_nonneg ..)
  have cv : ConvexOn ℝ univ (solo x a f) := by
    refine ⟨convex_univ, ?_⟩
    intro r _ z _ m n hm hn _
    rw [smul_eq_mul,smul_eq_mul,←solo_smul _ _ _ hm, ←solo_smul _ _ _ hn]
    simpa only [add_zero] using! solo_recede a f x good_zero (m • r) (n • z)
  have cv' : Convex ℝ {r | solo x a f r ≤ 0} := by simpa using cv.convex_le 0
  by_contra bad
  obtain ⟨g,b,lt,gt⟩ := geometric_hahn_banach_closed_point cv'
    (isClosed_le (continuousOn_univ.mp (cv.continuousOn isOpen_univ)) continuous_const)
    (show q ∉ {r | solo x a f r ≤ 0} from bad)
  let y := (InnerProductSpace.toDual ℝ (Space ι)).symm
    (g.comp (dual ι).symm.toContinuousLinearMap)
  have e (r : Face ι) : r (mom ι y) = g r := by
    rw [← dual_inner, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simp
  have bp : 0 < b := by simpa using lt 0 (solo_zero ..).le
  have mem : mom ι y ∈ k.cone := exactly _ fun r m => by
    rw [e]
    by_contra! pos
    have le : solo x a f ((b/g r) • r) ≤ 0 := by rw [solo_smul _ _ _ (div_nonneg bp.le pos.le),
      ray r m,mul_zero]
    exact (lt _ le).ne (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ pos.ne'])
  rw [← e] at gt
  obtain ⟨s,hs,u,hu,eq⟩ := mem
  apply (bp.trans gt).not_ge
  rw [eq,map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hs (low u hu)

variable [WAPI]
open Filter Kit

-- Same proof as OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Estate.flank_reel;
-- naming its witness.
private lemma rim (E : Estate L) {Ω : Type} [Finite Ω] [Nonempty Ω]
    {x : Reel C Ω α} (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    Flank (L.desk hx) F n f (L.desk (hx.upgrade
      (T := record (F.site n) f) good_record)) := by
  have hT : (record (K := K) (F.site n) f).Good := good_record
  constructor
  · exact L.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · intro t
    exact hx.flank_liquid (F.site n) f (fun w => good_manifest S K (t w))
  · intro v U i bd e g
    apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
    refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
    intro t _
    filter_upwards [Clock.eventually_now t] with s hs
    refine ⟨s.now,hs,?_⟩
    rw [Scene.shift_zero]
    simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
    exact holds_record.add_left
  · rw [desk_e,desk_e]
    exact hx.flank F n hn f

lemma rims (E : Estate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N, flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      ∀ r ∈ N, solo (st y) a id r = 0 ∧ y.Wall (frame a) (dual ι r) id := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨x, Desk.Carries.refl x id, le_rfl, by simp, by simp⟩
  | @insert r N ne ih =>
    simp only [Finset.mem_insert, not_or] at nz
    obtain ⟨y,j,h,p,b⟩ := ih nz.2
    let hy := (st y).ready
    let T := tap (K := K) a (@id α) r
    have g : T.Good := good_record
    let z := L.desk (hy.upgrade g)
    have nr : dual ι r ≠ 0 := by simpa using Ne.symm nz.1
    have v : Flank y (frame a) (dual ι r) id z := rim E hy (frame a) _ nr id
    refine ⟨z,j.trans v.carry,(v.liquid 0).trans h, ?_, ?_⟩
    · rw [Finset.sum_insert ne, add_mul, add_comm, ← sub_add_sub_cancel x.e y.e z.e]
      exact add_le_add p v.loss
    intro q mq
    rcases Finset.mem_insert.mp mq with rfl | m
    · refine ⟨le_antisymm ((hy.upgrade_base .cold g g zero_le_one).trans ?_) (solo_nonneg ..),
        v.wall⟩
      rw [scale_one,one_mul,sub_nonpos]
      apply le_of_eq
      refine hy.roll.record_free _ g (.of_forall fun s => RD.holds ?_)
      rw [Reel.trial_cfg]
      exact (holds_record.pull _).add_left
    refine ⟨le_antisymm ?_ (solo_nonneg ..), (b q m).2.carry v.carry⟩
    exact (hy.upgrade_na (by constructor) g good_record).trans (b q m).1.le

lemma castwalls (E : Estate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p, p ∈ k.cone ↔ ∀ f ∈ N, f p ≤ 0) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N, flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      Hue a (st y) k id ∧ ∀ f, Haze a k y f := by
  obtain ⟨y,j,h,p,b⟩ := rims E x a N nz
  exact ⟨y,j,h,p,hue_walls N (fun p => (exactly p).mpr) (fun f m => (b f m).1),
    fun f => haze_walls N nz exactly (fun g m => (b g m).2.comp f)⟩

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Mask_Broad -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open DeskTheory.Proof Config Set
open scoped Classical

private def tilt (u : ℝ) (i : ι) (r : ℝ) :=
  r • coord (some i) - u • coord none

variable {u : ℝ}

private lemma tilt_ok (hu : 0 < u) (a : Chart S ι) (i : ι) (r : ℝ) (e : |r| = 1) :
    tilt u i r ≠ 0 ∧ flankFee (frame a) (dual ι (tilt u i r)) ≤ u⁻¹ := by
  let q := dual ι (tilt u i r)
  have eq : q = Scene.xy (-u) (PiLp.single 2 i r) := by
    apply ext_inner_right ℝ
    intro p
    rw [dual_inner]
    simp [tilt, WithLp.prod_inner_apply,Scene.xy,EuclideanSpace.inner_single_left]
    ring
  have fst : q.fst = -u := by rw [eq]; rfl
  have k : ‖q‖^2 = u^2 + 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,eq]
    simp [Scene.xy,e]
  have lo : u ≤ ‖q‖ := by nlinarith only [k, norm_nonneg q]
  have hi : ‖q‖ ≤ u + 1 := by nlinarith only [k, hu]
  refine ⟨fun n => (norm_pos_iff.mp (hu.trans_le lo)) (by unfold q; rw [n,map_zero]), ?_⟩
  change (1 + q.fst / ‖q‖) / 2 ≤ _
  rw [fst,one_add_div (hu.trans_le lo).ne']

  have qp := hu.trans_le lo
  field_simp
  nlinarith only [lo,hu,hi]

variable [Nonempty ι]

private lemma tilts (hu : 0 < u) (a : Chart S ι)
    (box : k.carrier = rect 0 (fun _ => 2*u)) :
    ∃ N : Finset (Face ι), 0 ∉ N ∧
      (∀ p, p ∈ k.cone ↔ ∀ r ∈ N, r p ≤ 0) ∧
      (∑ r ∈ N, flankFee (frame a) (dual ι r)) ≤ 2*Fintype.card ι*u⁻¹ := by
  let g : Bool × ι → Face ι := fun w => tilt u w.2 (if w.1 then 1 else -1)
  let N := Finset.univ.image g
  have ok (r) (m : r ∈ N) : r ≠ 0 ∧ flankFee (frame a) (dual ι r) ≤ u⁻¹ := by
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp m
    exact tilt_ok hu a i _ (by cases b <;> simp)
  refine ⟨N, fun m => (ok _ m).1 rfl, fun p => ?_,
    (Finset.sum_le_sum (fun _ m => (ok _ m).2)).trans ?_⟩
  · rw [Sector.cone_rect box]
    have w : p none * (2*u) / 2 = u * p none := by ring
    rw [Finset.forall_mem_image]
    simp [w,g,tilt,abs_le, forall_and]
    constructor
    · rintro ⟨_,l,h⟩; exact ⟨fun i => by linarith only [l i], h⟩
    · rintro ⟨l,h⟩
      refine ⟨nonneg_of_mul_nonneg_right ?_ hu, fun i => by linarith only [l i], h⟩
      let i : ι := Classical.ofNonempty
      linarith only [l i,h i]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have m : N.card ≤ 2 * Fintype.card ι :=
      Finset.card_image_le.trans (by simp)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) (by positivity)

variable [WAPI] {C : Costs S K} {L : Kit C}

lemma broaden (hu : 0 < u) (box : k.carrier = rect 0 (fun _ => 2*u))
    (E : Estate L) (x : Desk L.setup α) (a : Chart S ι) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ 2*Fintype.card ι*u⁻¹ * Real.log (Nat.card α) ∧
      Hue a (Kit.st y) k id ∧ ∀ f, Haze a k y f := by
  obtain ⟨N,n,m,b⟩ := tilts hu a box
  obtain ⟨y,j,h,p,r⟩ := castwalls E x a N n m
  have log : 0 ≤ Real.log (Nat.card α) := by
    rcases Nat.eq_zero_or_pos (Nat.card α) with e | e
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast e)
  rw [show rangeLog (@id α) = Real.log (Nat.card α) from by simp [rangeLog]] at p
  exact ⟨y,j,h,p.trans (mul_le_mul_of_nonneg_right b log),r⟩

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Mint -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}

open Spectrum

variable [Finite A] [IsGalois ℚ E.K]
variable {I : Type} [Finite I] {T : SKU E.K A} {r s fee : ℝ}

/-- Cash a family of shaded outputs; the joint ideal entropy is realized
less summed fog fees. -/
lemma mint_shaded' {r s : I → ℝ} (est : Estate E.kit) (g : τ.Good X)
    {f : E.Ω → I → A → ZMod m} {k : I → Sector ι}
    (l : τ.Live X f)
    (a : ∀ i, Shaded τ X (k i) T (r i) (s i) fee (fun u => f u i)) :
    ∃ (α : Type) (d : Station E.C α) (z : α → I → A → ℤ),
      E.lex.ht d ≤ (∑ root ∈ τ.roots, root.ht) ∧
      τ.H X f - Nat.card I * fee ≤ E.lex.rate d ∧
      Function.Injective z ∧
      ∀ i, Hue E.a d (k i) (fun u => z u i) ∧
        Lit E.a (k i) T (r i) (E.kit.box d) (fun u => z u i) ∧
        Fits T (s i) (fun u => z u i) := by
  choose x fog h using a
  let v := fun u i => fog i u
  let y := fun u i => x i u
  have t : τ.Live X v := .pi fun i => (h i).ghost
  have jy : τ.Live X (wrap y) := (Trace.Live.pi (f := y) fun i => (h i).live).wrap
  have w : ∀ᶠ c in E.lex.charts, ∀ i,
      Wash E.a (k i) T (r i) c.gallery (x i ∘ c.emb) (fog i ∘ c.emb) :=
    eventually_all.mpr fun i => (h i).wash
  obtain ⟨c,w,d,bd,e,color,tint⟩ := (w.and (pay_tint est g jy t (wrap_onto y))).exists
  refine ⟨_,d,Subtype.val,bd,(sub_le_sub ?_ ?_).trans e,Subtype.val_injective,
    fun i => ⟨Typed.tint (f := wrap y) (h i).typed color, tint_lit tint _ (· i) (w i),?_⟩⟩
  · rw [← add_zero (τ.H X (fun u => (wrap y u,v u)))]
    apply g.H_compare l (jy.pair t)
    apply may
    intro R
    rw [LEX.Env.tap,LEX.Env.tap, Realm.has_add, Realm.has_tap, Realm.has_tap]
    intro j
    apply Realm.Holds.pi
    intro i
    have p := (h i).diff_holds (j.2.map (fun q => q.2 i))
    have n : R.Holds (castLetter m (x i)) (vert 1) :=
      j.2.map fun q => castLetter _ (fun b => b.val i) q.1
    simpa only [sub_add_cancel] using p.add n
  · let := Fintype.ofFinite I
    refine (g.H_pi (fun i => (h i).ghost)).trans
      ((Finset.sum_le_sum (fun i _ => (h i).price)).trans ?_)
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨_,u,rfl⟩; exact (h i).fits u

lemma mint_shaded (est : Estate E.kit) (g : τ.Good X)
    {f : E.Ω → I → A → ZMod m} {k : I → Sector ι}
    (l : τ.Live X f)
    (a : ∀ i, Shaded τ X (k i) T r s fee (fun u => f u i)) :
    ∃ (α : Type) (d : Station E.C α) (z : α → I → A → ℤ),
      E.lex.ht d ≤ (∑ root ∈ τ.roots, root.ht) ∧
      τ.H X f - Nat.card I * fee ≤ E.lex.rate d ∧
      Function.Injective z ∧
      ∀ i, Hue E.a d (k i) (fun u => z u i) ∧
        Lit E.a (k i) T r (E.kit.box d) (fun u => z u i) ∧
        Fits T s (fun u => z u i) :=
  mint_shaded' est g l a

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Seat -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

open Spectrum

section
variable {E : LEX.Env}

lemma spot_carries (tr : E.kit.Traffic) {p : E.Spot} {c : E.Chart} (m : p ∈ c) :
    (E.kit.box p.st).Carries id c.gallery (p.sym ∘ c.emb) := by
  rw [show p.sym ∘ c.emb = c.ctx.sym ⟨p,m⟩ from funext (Chart.emb_at m)]
  exact tr.inlet p.st.ready _ (Kit.rig_zero_inlet c.ctx ⟨p,m⟩)

lemma seat_carries (tr : E.kit.Traffic) {d : Station E.C A} (s : E.Seat d) :
    ∀ᶠ c in E.charts, (E.kit.box d).Carries id c.gallery (s.sym ∘ c.emb) := by
  filter_upwards [(LEX.Env.Chart.sound_roots {s.root}).charts] with c m
  have a : Spot.root s.root ∈ c := m (by simp)
  exact (tr.inlet d.ready s.root.st.ready s.iso.inlet).trans ((spot_carries tr a).comp s.read)

end

variable {d : Station E.C B}

lemma Clear.seat [WAPI] [IsGalois ℚ E.K] (tr : E.kit.Traffic) (z : E.lex.Seat d)
    {T : SKU E.K A} {r s : ℝ} {x : B → A → ℤ}
    (h : Hue E.a d k x)
    (j : Lit E.a k T r (E.kit.box d) x)
    (b : Fits T s x) :
    Clear k T r s (x ∘ z.sym) where
  typed := h.seat z
  lit := (seat_carries (E := E.lex) tr z).mono fun _ m => j.carry (m.comp x)
  fits _ := b _

lemma Flake.seat (tr : E.kit.Traffic) (z : E.lex.Seat d)
    {y : B → ℤ}
    (h : Hue E.a d k y)
    (j : Haze E.a k (E.kit.box d) y)
    (b : ANG.fits y 1) :
    Flake k (y ∘ z.sym) where
  typed := h.seat z
  haze := (seat_carries (E := E.lex) tr z).mono fun _ m => j.carry (m.comp y)
  fits _ := b _

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Spill_Dress -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}

namespace Split
variable (s : Split k f)

private lemma crisp_pair (est : Estate E.kit)
    {x : E.Ω → ℤ} {n : ℕ} {name : E.lex.Name n (s.kind m)}
    (p : (s.key n name).pad = s.pad (modSignal m x))
    {c : E.lex.Chart} (j : Spot.key (s.key n name) ∈ c) :
    Crisp E.a s.l c.gallery (s.minus m x ∘ c.emb) ∧
    Crisp E.a s.r c.gallery (s.plus m x ∘ c.emb) := by
  let l := sectorReady E.C E.a s.l (ZMod m)
  let r := sectorReady E.C E.a s.r (ZMod m)
  have pair : (E.kit.desk (l.prod r)).Carries id c.gallery (s.pad (modSignal m x) ∘ c.emb) := by
    rw [← p]
    exact spot_carries est.traffic j
  let z := fun a : ZMod m => (a.val : ℤ)
  exact ⟨(crisp_fresh est E.a s.l z).carry
      (((est.traffic.inlet l (l.prod r) Reel.inlet_left).trans (pair.comp Prod.fst)).comp z),
    (crisp_fresh est E.a s.r z).carry
      (((est.traffic.inlet r (l.prod r) (f := Prod.snd)
        ⟨Prod.snd, Prod.snd_surjective, rfl, fun _ => ⟨_,add_comm _ _⟩⟩).trans (pair.comp Prod.snd)).comp z)⟩

private lemma one (est : Estate E.kit)
    {x : E.Ω → ℤ} {w L H : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hh : 2 ≤ H) (max : w * H^3 ≤ Real.exp L)
    (b : fits x w) (t : Typed k x)
    (g : τ.Good X) (live : τ.Live X x) :
    ∃ y z, Typed s.l y ∧ Typed s.r z ∧ fits y (w * H^3) ∧
      τ.Live X y ∧ τ.Live X (x-y-z) ∧
      τ.H X (x-y-z) ≤ spillage L H * (E.D / E.Z) ∧
      ∀ᶠ c in E.lex.charts, Crisp E.a s.l c.gallery (y ∘ c.emb) ∧
        Crisp E.a s.r c.gallery (z ∘ c.emb) := by
  have dp := div_pos E.D_pos E.Z_pos
  by_cases n : ∀ u v, x u = x v
  · refine ⟨0,0,.zero,.zero,fun u => by simpa using (show 0 ≤ w * H^3 by positivity),
      live_const (fun _ _ => rfl),?_⟩
    rw [sub_zero, sub_zero,g.H_zero n]
    exact ⟨live, by unfold spillage; positivity, .of_forall fun _ => ⟨Crisp.zero,Crisp.zero⟩⟩
  have bw : 1 ≤ w := by
    by_contra! he
    apply n
    have e (u) : |x u| < 1 := by exact_mod_cast (b u).trans_lt he
    intro u v
    have := abs_lt.mp (e u)
    have := abs_lt.mp (e v)
    omega
  let q := ⌈w*H^2⌉₊
  have lo : w*H^2 ≤ q := Nat.le_ceil _
  have hi : (q : ℝ) ≤ w*H^3 := calc
    _ ≤ w*H^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by
      have e : 1 ≤ w*H^2 := one_le_mul_of_one_le_of_one_le bw (one_le_pow₀ (by linarith))
      nlinarith only [hh,e]
  obtain ⟨q,lo,hi⟩ : ∃ q : ℕ, w*H^2 ≤ q ∧ (q:ℝ) ≤ w*H^3 := ⟨q,lo,hi⟩
  have qp : 0 < (q : ℝ) := (by positivity : 0 < w*H^2).trans_le lo
  have : NeZero q := ⟨by exact_mod_cast qp.ne'⟩
  have p : Typed k (modSignal q x) := t.map _
  rcases s.cases p with ⟨e,_⟩ | ⟨d,N,_,pad,m⟩
  · exact (n (fun u v => b.mod_eq ((show 2*w < w*H^2 by nlinarith only [bw, show 2 < H^2 by nlinarith only [hh]]).trans_le lo) u v (e u v))).elim
  have a := (live.map _).split (s.enabled p)
  have l : τ.Live X (s.minus q x) := a.map (fun z => (z.1.val : ℤ))
  have r : τ.Live X (s.plus q x) := a.map (fun z => (z.2.val : ℤ))
  have j : τ.Live X (s.spill q x) := (live.map₂ l (·-·)).map₂ r (·-·)
  refine ⟨s.minus q x, s.plus q x, s.minus_typed t, s.plus_typed t, (onPaper_fits _).mono hi,
    l,j,(s.spill_fee hh (b.mono ((le_div_iff₀ (by positivity)).mpr lo)) t g j).trans ?_,
    m.mono fun _ => s.crisp_pair est pad⟩
  have fee := (Real.log_le_iff_le_exp qp).mpr (hi.trans max)
  unfold spillage
  gcongr

lemma dress (est : Estate E.kit)
    [Finite A] {T : SKU E.K A} {x : E.Ω → A → ℤ} {w L H : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hh : 2 ≤ H)
    (max : ∀ i, w*H^3 * Real.exp (T.width i) ≤ Real.exp L)
    (b : Fits T w x) (t : Typed k x)
    (g : τ.Good X) (live : τ.Live X x) :
    ∃ y z : E.Ω → A → ℤ, Typed s.l y ∧ Typed s.r z ∧ Fits T (w * H^3) y ∧
      τ.Live X y ∧ τ.Live X (x-y-z) ∧
      τ.H X (x-y-z) ≤ Nat.card A * (spillage L H * (E.D / E.Z)) ∧
      ∀ᶠ c in E.lex.charts, ∀ i,
        Crisp E.a s.l c.gallery (fun u => y (c.emb u) i) ∧
        Crisp E.a s.r c.gallery (fun u => z (c.emb u) i) := by
  let := Fintype.ofFinite A
  choose y z a d f l j p e using fun i => s.one est
    (mul_nonneg hw (Real.exp_pos (T.width i)).le) hl hh
    (by rw [mul_right_comm]; exact max i) (fun u => b u i)
    (t.map (· i)) g (live.map (· i))
  refine ⟨fun u i => y i u, fun u i => z i u, .pi a, .pi d, fun u i => ?_,
    Trace.Live.pi l, Trace.Live.pi j, (g.H_pi j).trans ?_, eventually_all.mpr e⟩
  · rw [mul_right_comm]; exact f i u
  refine (Finset.sum_le_sum (fun i _ => p i)).trans ?_
  simp [Nat.card_eq_fintype_card]

end Split
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Spill_Dyed -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}

variable [Finite A] {n : ℕ} {z : Sector ι} {T : SKU E.K A}
    {ideal : E.Ω → A → ZMod m} {x fog : E.Ω → A → ℤ}
    {H L r w fee : ℝ}

private abbrev readMod (m : ℕ) (i : A) (x : E.Ω → A → ℤ) := fun u => (x u i : ZMod m)

private lemma to_shade
    (est : Estate E.kit) (g : τ.Good X) (hl : 0 ≤ L) (hh : 2 ≤ H)
    (p : Peel z k n) (hw : 0 ≤ w)
    (max : ∀ i, w * (H^3)^n * Real.exp (T.width i) ≤ Real.exp L)
    (b : Fits T w x) (t : Typed k x) (color : Colorful fog)
    (live : τ.Live X x) (ghost : τ.Live X fog)
    (price : τ.H X fog ≤ fee)
    (ink : ∀ᶠ c in E.lex.charts, Inky E.a z T r c.gallery ((x+fog) ∘ c.emb))
    (fresh : n = 0 → ∀ᶠ c in E.lex.charts, ∀ i,
      Crisp E.a k c.gallery (fun u => x (c.emb u) i))
    (tracks : ∀ i, Agree (fun u => ideal u i) (proj z (readMod m i (x+fog)))) :
    Shaded τ X z T r (w * (H^3)^n)
      (fee + n * (Nat.card A * (spillage L H * (E.D / E.Z)))) ideal := by
  induction p generalizing x fog w fee with
  | refl =>
    rw [pow_zero, mul_one,Nat.cast_zero,zero_mul,add_zero]
    refine ⟨x,fog,t,b,color,live,ghost,price,
      (ink.and (fresh rfl)).mono (fun _ h => Inky.wash h.1 h.2), ?_⟩
    intro i
    have tx : Typed z (readMod m i x) := t.map fun x => (x i : ZMod m)
    have cy : Colorful (readMod m i fog) := color.map fun x => (x i : ZMod m)
    specialize tracks i
    rw [show readMod m i (x+fog) = readMod m i x + readMod m i fog from
      funext fun _ => Int.cast_add ..] at tracks
    refine ((tracks.trans (proj_add z tx.color cy)).sub (proj_of_typed tx).symm).trans ?_
    apply Agree.of_eq
    rw [add_sub_cancel_left]
  | @step k f n s p ih =>
    have rise : 1 ≤ H^3 := one_le_pow₀ (by linarith)
    rw [pow_succ', ← mul_assoc] at max ⊢
    obtain ⟨y,d,ty,td,by',ly,le,pr,j⟩ := s.dress est hw hl hh (fun i =>
      le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ rise)) (Real.exp_pos _).le) (max i))
      b t g live
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_left_comm, add_comm ((n:ℝ) * _)]
    have e : y + (fog + (x-y-d)) = (x+fog)-d := by abel
    refine ih (by positivity) max by' ty (color.add ((t.color.sub ty.color).sub td.color))
      ly (ghost.map₂ le (·+·)) ((fee_add g ghost le).trans (add_le_add price pr))
      ?_ (fun _ => j.mono fun _ h i => (h i).1) ?_
    · rw [e]
      filter_upwards [ink,j] with c hc h
      exact hc.discard (Y := d ∘ c.emb) (fun i => (h i).2) (s.out p.le)
    · rw [e]
      intro i
      rw [show readMod m i (x+fog-d) = readMod m i (x+fog) - readMod m i d from
        funext fun _ => Int.cast_sub ..]
      have ca : Colorful (readMod m i (x+fog)) := (t.color.add color).map fun x => (x i : ZMod m)
      have ta : Typed s.r (readMod m i d) := td.map fun x => (x i : ZMod m)
      refine (tracks i).trans ((proj_sub z ca ta.color).trans ?_).symm
      simpa only [sub_zero] using (Agree.refl (proj z (readMod m i (x+fog)))).sub
        (agree_zero.mpr (proj_orthogonal ta (s.ortho p.le)))

variable [PrismAPI] [IsGalois ℚ E.K] [Nonempty ι]
  {l : Sector ι} {δ : ℝ} {y : E.Ω → ℤ}

/-- Dial-independent single product. -/
theorem dyed (est : Estate E.kit) (g : τ.Good X)
    (hl : 0 ≤ L) (hh : 2 ≤ H) (hw : 0 ≤ w)
    (max : ∀ i, w * (H^3)^(2 * Fintype.card ι) * Real.exp (T.width i) ≤ Real.exp L)
    (live : τ.Live X x) (live' : τ.Live X y)
    (c : Clear k T r w x) (a : Flake l y)
    (box : ∃ c w, z.carrier = rect c w) (h : Grazes k l z δ)
    (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    Shaded τ X z T (r + 2*δ) (w * (H^3)^(2 * Fintype.card ι))
      ((2 * Fintype.card ι : ℝ) * (Nat.card A * (spillage L H * (E.D / E.Z))))
      (stroke z m x y) := by
  obtain ⟨K,n,b,d,p,s,e⟩ := peel_path k l box
  have u : w * (H^3)^n ≤ w * (H^3)^(2 * Fintype.card ι) := by
    gcongr; exact one_le_pow₀ (by linarith)
  refine Shaded.mono (to_shade (x := mix x y) est g hl hh p hw
    (fun i => (mul_le_mul_of_nonneg_right u (Real.exp_pos _).le).trans (max i))
    ?_ ?_ .zero (live.map₂ live' (fun x y i => x i * y)) (live_const fun _ _ => rfl)
    (g.H_zero fun _ _ => rfl).le ?_ (fun e => (s.ne' e).elim) ?_) le_rfl u ?_
  · intro v i
    rw [mix, Int.cast_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (a.fits v)).trans (c.fits v i)
  · exact ((c.typed.mono b).pair (a.typed.mono d)).map (fun v i => v.1 i * v.2)
  · rw [add_zero]
    filter_upwards [c.lit,a.haze] with chart cx ay
    exact pmix_inky (est.forward _) cx ay h hn hs
  · intro i
    rw [add_zero]
    apply Agree.of_eq
    unfold stroke
    apply congrArg (proj z)
    exact funext fun _ => (Int.cast_mul ..).symm
  · have := div_pos E.D_pos E.Z_pos
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by unfold spillage; positivity)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Grazes -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind

variable {ι : Type} [Fintype ι]

lemma grazes_slice {k l z : Sector ι} {b : ℝ}
    (h : ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ z.cone → (p+q) none = 1 → q none ≤ b) :
    Grazes k l z b := by
  intro p mk q ml mz
  rcases (Sector.nonneg mz).eq_or_lt with e|e
  · rw [←e,mul_zero]
    rw [Pi.add_apply] at e
    linarith only [e,Sector.nonneg mk]
  have r := (inv_pos.mpr e).le
  apply (inv_mul_le_iff₀ e).mp ?_ |>.trans (mul_comm _ b).le
  exact h _ (Sector.smul r mk) _ (Sector.smul r ml) (by rw [←smul_add]; exact Sector.smul r mz)
    (by rw [←smul_add]; exact inv_mul_cancel₀ e.ne')

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Tag_Preserve -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open ANG Wind OAI.NumberTheory.RankCircuits Spectrum DeskTheory

variable {K A : Type} [Field K] [NumberField K] {S : Scene} {P : Setup K S}
variable {α β : Type} {x : Desk P α} {y : Desk P β}
variable {T : SKU K A} {f : α → A → ℤ} {g : β → A → ℤ}
variable {b b' w w' : ℝ}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

/-- Stronger fit with lighting. -/
structure Costume (a : Chart S ι) (k : Sector ι) (T : SKU K A) (w b : ℝ)
    (x : Desk P α) (f : α → A → ℤ) : Prop where
  lit : Lit a k T b x f
  fits : Fits T (Real.exp w) f

lemma Costume.mono (h : Costume a k T w b x f) (wi : w ≤ w') (tr : b ≤ b') :
    Costume a k T w' b' x f :=
  ⟨h.lit.mono tr, fun u i => (h.fits u i).trans (by gcongr)⟩

lemma Costume.carry [WAPI] [IsGalois ℚ K] (h : Costume a k T w b x f) (z : β → α)
    (p : x.Carries id y z) : Costume a k T w b y (f ∘ z) :=
  ⟨h.lit.carry (p.comp f), fun u i => h.fits (z u) i⟩

lemma Costume.fit (h : Costume a k T w b x f) : T.Fit w b x f := by
  refine ⟨fun u i => ?_,h.lit.1⟩
  rw [Real.exp_add,mul_comm]
  exact h.fits u i
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end
