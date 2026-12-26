import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Scale
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Convex.Hull
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase23
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Rify

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Inv_Bundle -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {g : Grid} {α β K I : Shape g}

/-- A lot of keys, presented on one shape.
`coords` unpacks a signal into the constituent signals by invertible wiring. -/
structure Bundle (C : Catalog g) (α : Shape g) where
  l : SlotList C.Key
  coords : α.Iso (l.bundle C)

variable {C : Catalog g} {ι : Type} [Fintype ι]

abbrev SlotList.wrap (C : Catalog g) (l : SlotList C.Key) : Bundle C (l.bundle C) :=
  ⟨l, .refl _ _⟩

namespace Bundle

theorem vol (x : Bundle C α) :
    α.vol = ∑ j, (C.shape (x.l.slot j)).vol := by
  rw [Shape.vol_eq_of_iso x.coords, SlotList.vol_bundle]

abbrev slots (x : Bundle C α) : SlotList C.Slot := x.l.map .key

/-- A context where queries directly use the full label on shape α. -/
abbrev ctx (x : Bundle C α) : Ctx C.Sym where
  toSlotList := x.slots
  Ω := α.Label
  symbols := (Equiv.arrowCongr (.refl _) x.coords.toEquiv).trans (x.l.lot C).symbols

@[simp] theorem sym (x : Bundle C α) (j : x.l.I) (u : α.Label) (r) :
    x.ctx.sym j u r = x.coords (u r) j := rfl

/-- Change of view to another shape via wiring. -/
abbrev turn (x : Bundle C α) (e : α.Iso β) : Bundle C β :=
  ⟨x.l, e.symm.trans x.coords⟩

@[simp] theorem turn_coords (x : Bundle C α) (e : α.Iso β) (v : β.Sig) :
    (x.turn e).coords v = x.coords (e.symm v) := rfl

abbrev single (C : Catalog g) (k : C.Key) : Bundle C (C.shape k) where
  l := .single k
  coords := {
    toFun u _ := u, invFun v := v ()
    left_inv _ := rfl, right_inv _ := rfl
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp] theorem single_coords (C : Catalog g) (k : C.Key) (u) (j) :
    (single C k).coords u j = u := rfl

abbrev prod (x : Bundle C α) (y : Bundle C β) : Bundle C (α.prod β) where
  l := x.l.prod y.l
  coords := (x.coords.prodCongr y.coords).trans <|
    LinearEquiv.symm (LinearEquiv.sumPiEquivProdPi g.𝕜 _ _
      (fun j => (C.shape ((x.l.prod y.l).slot j)).Sig))

@[simp] theorem prod_coords_inl (x : Bundle C α) (y : Bundle C β) (u) (j) :
    (x.prod y).coords u (.inl j) = x.coords u.1 j := rfl

@[simp] theorem prod_coords_inr (x : Bundle C α) (y : Bundle C β) (u) (j) :
    (x.prod y).coords u (.inr j) = y.coords u.2 j := rfl

variable {γ : ι → Shape g}

abbrev pi (z : ∀ i, Bundle C (γ i)) : Bundle C (Shape.pi γ) where
  l := SlotList.pi fun i => (z i).l
  coords := (LinearEquiv.piCongrRight fun i => (z i).coords).trans
    (LinearEquiv.piCurry g.𝕜 (fun i j => (C.shape ((z i).l.slot j)).Sig)).symm

@[simp] theorem pi_coords (z : ∀ i, Bundle C (γ i)) (u) (s) :
    (pi z).coords u s = (z s.1).coords (u s.1) s.2 := rfl

abbrev nil (C : Catalog g) : Bundle C (Shape.empty g) where
  l := .nil _
  coords := {
    toFun _ := fun x => Empty.elim x
    invFun _ := fun x => Empty.elim x
    left_inv _ := funext fun x => Empty.elim x
    right_inv _ := funext fun x => Empty.elim x
    map_add' _ _ := funext fun x => Empty.elim x
    map_smul' _ _ := funext fun x => Empty.elim x }

/-- An exact read from a bundle. -/
abbrev read (x : Bundle C α) (d : ℝ) {Λ : Type} (f : α.Label → Λ) {P : Ports} :
    Block C.Sym P := ⟨x.ctx, 0, Test.exact d f⟩

/-- Read the image projection; whole bundle starts at s. -/
abbrev proj (x : Bundle C (K.prod I)) (s d : ℝ) {P : Ports} : Block C.Sym P :=
  ⟨x.ctx, fun _ => s, Test.exact d (fun u r => (u r).2)⟩

end Bundle

namespace Db

variable {S : Clock}

/-- Entropy (block price: cold, starts 0, exact read at depth 1) of full label. -/
def full (p : Db C.Sym S) (x : Bundle C α) : ℝ := p.ent x.ctx id

/-- Entropy of label difference. Two separate copies even if `x = y`! -/
def diff (p : Db C.Sym S) (x y : Bundle C α) : ℝ :=
  p.ent (x.prod y).ctx (fun u r => (u r).1 - (u r).2)

def proj (p : Db C.Sym S) (x : Bundle C (K.prod I)) : ℝ :=
  p.cost none (x.proj 0 1)

/-- Weighted rebate for a split. -/
def rebate (p : Db C.Sym S) (B : ℝ) (x : Bundle C (K.prod I)) : ℝ :=
  ∑ v : S.V, S.wt v * (p.cost none (x.proj 0 B) - p.cost (some v) (x.proj 0 B))

/-- Mixed entropy with kernel. -/
def minusK (p : Db C.Sym S) (x : Bundle C (K.prod I)) (k : Bundle C K) : ℝ :=
  p.ent (x.prod k).ctx (fun u r => (u r).1 - ((u r).2,0))

/-- Mixed entropy with image. -/
def minusI (p : Db C.Sym S) (i : Bundle C I) (x : Bundle C (K.prod I)) : ℝ :=
  p.ent (i.prod x).ctx (fun u r => (u r).1 - (u r).2.2)

end Db

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Palette -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv
open Gems
open scoped BigOperators

/-- Finite random seed (with fair bit for padding). -/
structure Roll where
  Ω : Type
  [fintype : Fintype Ω]
  [nonempty : Nonempty Ω]
  bit : Ω → Bool
  fair (f : Bool → ℝ) : 2 * (𝔼 t, f (bit t)) = f false + f true

instance (x : Roll) : Fintype x.Ω := x.fintype
instance (x : Roll) : Nonempty x.Ω := x.nonempty

variable {g : Grid}

/-- A cash coupon. Its applications/tests always use fresh instances of the noise keys.
The same random choice is used in joint coupons. -/
structure Coupon (C : Catalog.{0,0} g) (r : Roll) where
  src : Shape g
  fog : Shape g
  noise : Bundle C fog
  dst : r.Ω → Shape g
  test : (t : r.Ω) → (src.prod fog).Hom (dst t)
  S : ℝ

namespace Coupon

variable {C : Catalog.{0,0} g} {r : Roll}

abbrev pi {ι : Type} [Fintype ι] (d : ι → Coupon C r) : Coupon C r where
  src := .pi fun i => (d i).src
  fog := .pi fun i => (d i).fog
  noise := .pi fun i => (d i).noise
  dst t := .pi fun i => (d i).dst t
  test t := {
    toFun x i := (d i).test t (x.1 i, x.2 i)
    map_add' x y := funext fun i => map_add ((d i).test t) (x.1 i, x.2 i) (y.1 i, y.2 i)
    map_smul' a x := funext fun i => map_smul ((d i).test t) a (x.1 i, x.2 i) }
  S := ∑ i, (d i).S

/-- Padding for unused cargo: read it half the time (designed for nominal cash value zero). -/
abbrev pad (C : Catalog.{0,0} g) (r : Roll) (α : Shape g) : Coupon C r where
  src := α
  fog := .empty g
  noise := .nil C
  dst _ := α
  test t := if r.bit t then LinearMap.fst _ _ _ else 0
  S := 0

/-- Roll-averaged entropy of coupon measurement. Input bundle from the target catalog;
noise keys mapped there by renaming. -/
def ask {K : Clock} {W : Catalog g} (d : Coupon C r)
    (ρ : Rename C.Sym W.Sym) (p : Db W.Sym K) (x : Bundle W d.src) : ℝ :=
  𝔼 t, p.ent (x.ctx.prod (ρ.ctx d.noise.ctx)) (fun u j => d.test t (u.1 j, u.2 j))

end Coupon

/-- Palette of primitives and coupons, with scale bound constraints.
Includes primitive rates and costs and enough free keys of rate zero.
`accept` specifies the coupons the bank needs to honor. -/
structure Palette where
  g : Grid
  C : Catalog.{0,0} g
  K : Clock
  s : Scale
  rate : C.Slot → ℝ
  cost : C.Slot → ℝ
  roll : Roll
  accept : Coupon C roll → Prop
  pads (α : Shape g) (h : α.vol ≤ s.M) : accept (.pad C roll α)

  wt_nn (v) : 0 ≤ K.wt v
  wt_le : ∑ v, K.wt v ≤ s.l

  vol_le (k) : (C.shape k).vol ≤ s.M
  rate_nn (a) : 0 ≤ rate a
  rate_le (a) : rate a ≤ (s.M : ℝ) ^ 4
  cost_nn (a) : 0 ≤ cost a
  cost_le (a) : cost a ≤ (s.M : ℝ) ^ 4

  zero (α : Shape g) (h : α.vol ≤ s.M) : ∃ k : C.Key,
    Nonempty ((C.shape k).Iso α) ∧ rate (.key k) = 0 ∧ cost (.key k) = 0

  src_le {d} (h : accept d) : d.src.vol ≤ s.M
  noise_le {d} (h : accept d) : d.noise.l.size ≤ s.M
  S_le {d} (h : accept d) : |d.S| ≤ (s.M : ℝ) ^ 5

end OAI.NumberTheory.EllipticRank.Inv
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Contract -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

def SlotList.total {W V : Type*} [AddCommMonoid V] (l : SlotList W) (f : W → V) : V :=
  ∑ i, f (l.slot i)

def SlotList.All {W : Type*} (l : SlotList W) (f : W → Prop) : Prop :=
  ∀ i, f (l.slot i)

def Catalog.Slot.All {g : Grid} {C : Catalog g} (f : C.Key → Prop) : C.Slot → Prop
  | .key k => f k
  | .aux _ => True

/-- Both sides for starts; only upper bound needed on other reads. -/
def Block.Clamp {W : Type*} {α : W → Type} {P : Ports} (A : Block α P) (d : ℝ) : Prop :=
  (∀ i, |A.s i| ≤ d) ∧ ∀ r ∈ A.t, r.depth ≤ d

/-- Entropy of single key. -/
def Db.rkey {g : Grid} {C : Catalog g} {K : Clock} (p : Db C.Sym K) (k : C.Key) : ℝ :=
  p.rate (.key k)

namespace Catalog.Fork

variable {g : Grid} {C : Catalog.{0,0} g}

abbrev input (f : C.Fork) : Bundle C.tokens (f.K.shape.prod f.I.shape) :=
  (f.src.wrap C.tokens).turn f.e

end Catalog.Fork

end OAI.NumberTheory.EllipticRank.Gems

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable (P : Palette)

/-- The blanket price table. -/
abbrev Table := Db P.C.tokens.Sym P.K

def Good (t : P.C.Tok) : Prop := t.Fits P.s.M ∧ t.depth ≤ P.s.J

def GoodFork (f : P.C.Fork) : Prop := f.Fits P.s.M ∧ f.depth ≤ P.s.J

def GoodLot (l : SlotList P.C.Tok) : Prop := l.size ≤ P.s.M ∧ l.All P.Good

/-- Token menus. -/
structure Menu where
  keys : Finset P.C.Tok
  card : keys.card ≤ P.s.M
  good : ∀ t ∈ keys, P.Good t

/-- Additional envelope. Arbitrary invariant requested as a ticket (for example
physical realization of prices on contexts using a menu's generators).
Constraint asks for membership in its convex hull. -/
abbrev Extra := P.Menu → Set P.Table

variable {P}

/-- Slots in scope of this menu. Allows primitives and auxiliaries, subject to total size. -/
def Menu.fits (m : P.Menu) (l : SlotList P.C.tokens.Slot) : Prop :=
  l.size ≤ P.s.M ^ 5 ∧ l.All (Catalog.Slot.All fun t =>
    t ∈ m.keys ∨ ∃ k, t = .seed k)

/-- Global price laws on the table (not just slots in scope of menus). -/
structure Blanket (p : P.Table) : Prop extends Db.Invariant p where
  bound (v A) {d} (hd : 0 ≤ d) (c : Block.Clamp A d) :
    |p.cost v A| ≤ d * (P.s.M : ℝ) ^ 20
  fresh (a : P.C.Slot) :
    |p.rate (P.C.offer.slot a) - P.rate a| ≤ (P.s.M : ℝ)⁻¹

/-- Menu-local price laws. -/
structure Prices (E : P.Extra) (m : P.Menu) (p : P.Table) : Prop where
  supports (c : Ctx P.C.tokens.Sym) (hc : m.fits c.toSlotList) :
    Db.Local p c (P.s.M : ℝ)⁻¹
  cap (t : P.C.Tok) (ht : t ∈ m.keys) :
    p.rkey t ≤ t.shape.vol

  abs_self (t : P.C.Tok) (ht : t ∈ m.keys) :
    p.diff (.single P.C.tokens t) (.single P.C.tokens t) ≤ p.rkey t + P.s.slack t.shape.vol
  extra : p ∈ convexHull ℝ (E m)

/-- Projection rate, split rate, and absorption laws. -/
structure Cut (p : P.Table) (f : P.C.Fork) : Prop where
  proj : |p.proj f.input - p.rkey f.i| ≤ (P.s.M : ℝ)⁻¹
  rate : |f.src.total p.rkey - p.rkey f.k - p.rkey f.i| ≤ (P.s.M : ℝ)⁻¹
  abs_ker : p.minusK f.input (.single P.C.tokens f.k) ≤ f.src.total p.rkey + P.s.slack f.shape.vol
  abs_img : p.minusI (.single P.C.tokens f.i) f.input ≤ p.rkey f.i + P.s.slack f.shape.vol

variable (P) in
/-- Height transactions (one per requested height law).
`reset` (change bundle on same shape); `split` (with or without rebate);
`cash` (exercise coupon). -/
inductive Trade
  | reset {α : Shape P.g} (x y : Bundle P.C.tokens α)
      (hx : P.GoodLot x.l) (hy : P.GoodLot y.l)
  | split (f : P.C.Fork) (good : P.GoodFork f) (earn : Bool)
  | cash (d : Coupon P.C P.roll) (accept : P.accept d)
      (x : Bundle P.C.tokens d.src) (good : P.GoodLot x.l)

namespace Trade

def input : P.Trade → SlotList P.C.Tok
  | .reset x .. => x.l
  | .split f .. => f.src
  | .cash _ _ x _ => x.l

def output : P.Trade → SlotList P.C.Tok
  | .reset _ y .. => y.l
  | .split f .. => .prod (.single f.k) (.single f.i)
  | .cash .. => .nil _

/-- Discount multiplier on height outputs. -/
def payout : P.Trade → ℝ
  | .split _ _ true => 1 - P.s.disc
  | _ => 1

/-- Payoff required (up to slack) to be covered by height debit in `Honest`. -/
def payoff (p : P.Table) : P.Trade → ℝ
  | .reset x y .. =>
      -P.s.L * (2 * p.diff x y - x.l.total p.rkey - y.l.total p.rkey)
  | .split _ _ false => 0
  | .split f _ true => p.rebate P.s.B f.input
  | .cash d _ x _ =>
      (P.s.L * x.l.total p.rkey - 2 * P.s.L * d.ask P.C.offer p x - d.S) / (1 + P.s.disc)

def vol (t : P.Trade) : ℝ := t.input.total (fun k => k.shape.vol)

/-- Height of input covers discounted output height plus payoff, up to slack. -/
def Honest (p : P.Table) (h : P.C.Tok → ℝ) (t : P.Trade) : Prop :=
  t.payout * t.output.total h + t.payoff p ≤ t.input.total h + P.s.slack t.vol

end Trade

/-- Global height laws. -/
structure Cap (h : P.C.Tok → ℝ) : Prop where
  nn (t) : 0 ≤ h t
  le (t) : h t ≤ (P.s.G : ℝ) ^ 3 * t.shape.vol
  offer (k) : h (.seed k) ≤ P.cost (.key k)

variable (P)

/-- Requests near-additivity for a disjoint juxtaposition. -/
structure Joint where
  v : Option P.K.V
  list : SlotList (Block P.C.tokens.Sym (P.K.ports v))
  size : list.size ≤ P.s.M
  total : (Block.pi list.slot).slots.size ≤ P.s.M ^ 5
  clamp (j) : (list.slot j).Clamp P.s.M
  good (j) : (list.slot j).slots.All (Catalog.Slot.All P.Good)

/-- A request unit: local price laws on a menu;
split price laws; height transaction; or a near-additivity instance.
For requirements see `Holds`. -/
inductive Ticket
  | menu (m : P.Menu)
  | cut (f : P.C.Fork) (good : P.GoodFork f)
  | trade (t : P.Trade)
  | add (j : P.Joint)

variable {P}

def Joint.Adds (p : P.Table) (j : P.Joint) : Prop :=
  |p.cost j.v (.pi j.list.slot) - j.list.total (p.cost j.v)| ≤ (P.s.M : ℝ)⁻¹

def Holds (E : P.Extra) (p : P.Table) (h : P.C.Tok → ℝ) : P.Ticket → Prop
  | .menu m => Prices E m p
  | .cut f _ => Cut p f
  | .trade t => t.Honest p h
  | .add j => j.Adds p

/-- **Inventory pricing contract.** Simultaneous prices and heights for every
small set of tickets. -/
def Contract (E : P.Extra) : Prop :=
  ∀ s : Finset P.Ticket, s.card ≤ P.s.M →
    ∃ (p : P.Table) (h : P.C.Tok → ℝ),
      Blanket p ∧ Cap h ∧ ∀ t ∈ s, Holds E p h t

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Slots -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace SlotList

variable {V : Type*} [AddCommMonoid V] (l l' : SlotList W)

theorem size_ofFamily [Fintype ι] (f : ι → W) :
    (ofFamily f).size = Fintype.card ι := rfl

theorem size_nil : (nil W).size = 0 := Fintype.card_empty
theorem size_single (w : W) : (single w).size = 1 := Fintype.card_unit

theorem size_prod : (l.prod l').size = l.size + l'.size := Fintype.card_sum
theorem size_pi [Fintype ι] (d : ι → SlotList W) :
    (pi d).size = ∑ i, (d i).size := Fintype.card_sigma
theorem size_map (f : W → W') : (l.map f).size = l.size := rfl

theorem total_ofFamily [Fintype ι] (f : ι → W) (g : W → V) :
    (ofFamily f).total g = ∑ i, g (f i) := rfl

theorem total_nil (g : W → V) : (nil W).total g = 0 :=
  Fintype.sum_empty (fun i : Empty => g (Empty.elim i))

theorem total_single (w : W) (g : W → V) : (single w).total g = g w :=
  Fintype.sum_unique (fun _ : Unit => g w)

theorem total_prod (g : W → V) : (l.prod l').total g = l.total g + l'.total g :=
  Fintype.sum_sum_type _

theorem total_pi [Fintype ι] (d : ι → SlotList W) (g : W → V) :
    (pi d).total g = ∑ i, (d i).total g :=
  Fintype.sum_sigma _

theorem total_map (f : W → W') (g : W' → V) :
    (l.map f).total g = l.total (fun w => g (f w)) := rfl

theorem total_const (v : V) : l.total (fun _ => v) = l.size • v := by
  simp [total,size]

theorem total_add (f g : W → V) :
    l.total (fun w => f w + g w) = l.total f + l.total g :=
  Finset.sum_add_distrib

theorem all_ofFamily [Fintype ι] (f : ι → W) (p : W → Prop) :
    (ofFamily f).All p ↔ ∀ i, p (f i) := .rfl

theorem all_nil {p : W → Prop} : (nil W).All p :=
  fun i => Empty.elim i

theorem all_single (w : W) (p : W → Prop) :
    (single w).All p ↔ p w :=
  ⟨fun h => h (), fun h _ => h⟩

theorem all_prod (p : W → Prop) :
    (l.prod l').All p ↔ l.All p ∧ l'.All p :=
  Sum.forall

theorem all_pi [Fintype ι] (d : ι → SlotList W) (p : W → Prop) :
    (pi d).All p ↔ ∀ i, (d i).All p :=
  Sigma.forall

theorem all_map (f : W → W') (p : W' → Prop) :
    (l.map f).All p ↔ l.All (fun w => p (f w)) := .rfl

/-- The multiset of slots. -/
def bag : Multiset W := l.total fun w => {w}

theorem bag_nil : (nil W).bag = 0 := total_nil _
theorem bag_single (w : W) : (single w).bag = {w} := total_single _ _
theorem bag_prod : (l.prod l').bag = l.bag + l'.bag := total_prod _ _ _
theorem bag_pi [Fintype ι] (d : ι → SlotList W) :
    (pi d).bag = ∑ i, (d i).bag := total_pi _ _

theorem bag_eq_map : l.bag = Finset.univ.val.map l.slot := by
  symm
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map l.slot), Multiset.map_map]
  rfl

theorem bag_map (f : W → W') :
    (l.map f).bag = l.bag.map f := by rw [bag_eq_map,bag_eq_map,Multiset.map_map]; rfl

theorem card_bag : l.bag.card = l.size := by
  simp [bag_eq_map,size]

theorem total_bag (f : W → V) : l.total f = (l.bag.map f).sum := by
  rw [bag_eq_map,Multiset.map_map]; rfl

theorem mem_bag {w : W} : w ∈ l.bag ↔ ∃ i, l.slot i = w := by simp [bag_eq_map]

theorem slot_mem (i : l.I) : l.slot i ∈ l.bag := l.mem_bag.mpr ⟨i,rfl⟩

theorem all_bag (p : W → Prop) : l.All p ↔ ∀ w ∈ l.bag, p w := by simp [mem_bag,All]

theorem fiber_card [DecidableEq W] (w : W) [Fintype {i // l.slot i = w}] :
    Fintype.card {i // l.slot i = w} = l.bag.count w := by
  rw [Fintype.card_subtype, bag_eq_map, Multiset.count_map]
  simp_rw [@eq_comm _ _ w]
  rfl

/-- Same bag iff reindexing. -/
theorem bag_eq_iff : l.bag = l'.bag ↔ ∃ e : l.I ≃ l'.I, ∀ i, l.slot i = l'.slot (e i) := by
  constructor
  · classical
    intro he
    let f (w : W) : {i // l.slot i = w} ≃ {i // l'.slot i = w} :=
      Fintype.equivOfCardEq (by rw [fiber_card, fiber_card, he])
    exact ⟨Equiv.ofFiberEquiv f, fun i => (Equiv.ofFiberEquiv_map f i).symm⟩
  · rintro ⟨e,h⟩
    unfold bag total
    exact Fintype.sum_equiv e _ _ (fun i => by rw [h])

theorem bag_onto : Function.Surjective (@bag W) := by
  intro b
  induction b using Multiset.induction_on with
  | empty => exact ⟨_,bag_nil⟩
  | @cons w b ih =>
    obtain ⟨d,rfl⟩ := ih
    exact ⟨(single w).prod d, by simp [bag_prod,bag_single]⟩

/-- Present multiset as slot list. -/
def ofBag (b : Multiset W) : SlotList W := (bag_onto b).choose

theorem bag_ofBag (b : Multiset W) : (ofBag b).bag = b := (bag_onto b).choose_spec

variable {l l'}

theorem total_congr {f g : W → V} (h : l.All fun w => f w = g w) :
    l.total f = l.total g :=
  Finset.sum_congr rfl (fun i _ => h i)

theorem total_le [PartialOrder V] [IsOrderedAddMonoid V]
    {f g : W → V} (h : l.All fun w => f w ≤ g w) :
    l.total f ≤ l.total g :=
  Finset.sum_le_sum (fun i _ => h i)

theorem total_nn [PartialOrder V] [IsOrderedAddMonoid V]
    {f : W → V} (h : l.All fun w => 0 ≤ f w) : 0 ≤ l.total f :=
  Finset.sum_nonneg (fun i _ => h i)

theorem total_bound {f : W → ℝ} {r : ℝ} (h : l.All fun w => f w ≤ r) :
    l.total f ≤ l.size * r :=
  (total_le h).trans_eq (by rw [total_const,nsmul_eq_mul])

theorem All.imp {p q : W → Prop} (hp : l.All p) (h : ∀ w, p w → q w) :
    l.All q :=
  fun i => h _ (hp i)

theorem All.sub {p : W → Prop} (hp : l.All p) (h : l'.bag ≤ l.bag) :
    l'.All p :=
  fun i => l.all_bag p |>.mp hp _ (Multiset.mem_of_le h (l'.slot_mem i))

theorem size_mono (h : l'.bag ≤ l.bag) : l'.size ≤ l.size := by
  simpa only [card_bag] using Multiset.card_le_card h

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Wallet -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open scoped Classical

variable (P)

/-- Port data include the rate, error allowance, optional toll key,
hero flag for execution results and an id for freshness. -/
structure Stamp where
  id : ℕ
  source : Option P.C.Key
  hero : Bool
  rate : ℝ
  err : ℝ
  nn : 0 ≤ err

/-- A wallet port. -/
structure Port where
  shape : Shape P.g
  stamp : P.Stamp

/-- Wallet catalog. -/
abbrev W : Catalog P.g where
  Key := P.Port
  shape := Port.shape
  Aux := P.C.Aux
  auxSym := P.C.auxSym

/-- Slot list in the wallet catalog. -/
abbrev Lot := SlotList P.W.Slot

/-- Fresh port stamp associated to a key. -/
def tag (k : P.C.Key) : P.Stamp where
  id := 0
  source := some k
  hero := false
  rate := P.rate (.key k)
  err := P.s.dust
  nn := by
    unfold Scale.dust Scale.H
    exact inv_nonneg_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)

abbrev supplier (k : P.C.Key) : P.Port :=
  ⟨P.C.shape k, P.tag k⟩

def supply : Rename P.C.Sym P.W.Sym where
  slot
    | .key k => .key (P.supplier k)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

variable {P} {α K I : Shape P.g}

/-- Supplier port tagged by a primitive key (unlimited). -/
def Port.Native (t : P.Port) : Prop := ∃ k, t = P.supplier k

def wrate : P.W.Slot → ℝ
  | .key k => k.stamp.rate
  | .aux a => P.rate (.aux a)

def werr : P.W.Slot → ℝ
  | .key k => k.stamp.err
  | .aux _ => P.s.dust

/-- Cost charged for using this slot in a move. -/
def toll : P.W.Slot → ℝ
  | .key k => k.stamp.source.elim 0 fun b => P.cost (.key b)
  | .aux a => P.cost (.aux a)

def Lot.bill (l : P.Lot) : ℝ := l.total toll

/-- Summed fixed rate. -/
def wr (x : Bundle P.W α) : ℝ := x.slots.total wrate

/-- Summed error allowance on rate. -/
def we (x : Bundle P.W α) : ℝ := x.slots.total werr

/-- The one-key bundle associated to a stamp. -/
abbrev Stamp.one (s : P.Stamp) (α : Shape P.g) : Bundle P.W α :=
  Bundle.single P.W ⟨α,s⟩

variable (P) in
/-- Assign a wallet port for each token; for seeds use the supplier port. -/
structure Mask where
  tag : P.C.Tok → P.Stamp
  seed (k) : tag (.seed k) = P.tag k

abbrev Mask.port (m : P.Mask) (t : P.C.Tok) : P.Port := ⟨t.shape, m.tag t⟩

def Mask.play (m : P.Mask) : Rename P.C.tokens.Sym P.W.Sym where
  slot
    | .key t => .key (m.port t)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

abbrev Mask.portfolio (m : P.Mask) (x : Bundle P.C.tokens α) : Bundle P.W α :=
  ⟨x.l.map m.port, x.coords⟩

variable (P) in
/-- Wallet state. Shelf counts, ink and net spend for accounting;
`q` price table; `wire` auxiliary price used in comparisons. -/
structure Wallet where
  shelf : P.Port → ℕ
  ink : ℝ
  spent : ℝ
  q : Db P.W.Sym P.K
  wire {K I : Shape P.g} (b : Bundle P.W (K.prod I)) (i : Bundle P.W I) : ℝ

/-- Requested cash redemption on a target portfolio. List of approved coupons,
applied *jointly* on components of the wired portfolio; see bank laws for conditions. -/
structure Bill (P : Palette) where
  coupons : SlotList (Coupon P.C P.roll)
  accept : coupons.All P.accept
  target : Bundle P.W (Coupon.pi coupons.slot).src

abbrev Bill.ticket (b : P.Bill) := Coupon.pi b.coupons.slot

def Bill.fee (b : P.Bill) := b.coupons.total fun d => P.s.fee d.src.vol

namespace Wallet

/-- Number of copies needed. -/
def needs (l : P.Lot) (k : P.Port) : ℕ :=
  l.total fun s => if s = .key k then 1 else 0

/-- A list can be drawn, counting occurrences of each port not supplied fresh. -/
def Has (w : P.Wallet) (l : P.Lot) : Prop :=
  ∀ k : P.Port, ¬ k.Native → needs l k ≤ w.shelf k

/-- A cold query. -/
abbrev Cold (P : Palette) := Block P.W.Sym Clock.dry

def cold (w : P.Wallet) (A : Cold P) := w.q.cost none A

structure Move (w : P.Wallet) (l : P.Lot) (w' : P.Wallet) : Prop where

  shelf (k) : w.shelf k ≤ w'.shelf k + needs l k
  ink : w'.ink ≤ w.ink + l.size
  spent : w'.spent ≤ w.spent + l.bill
  cold (A : Cold P) (h : w.Has (l.prod A.slots)) : w'.cold A ≤ w.cold A
  wire {K I : Shape P.g} (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)
      (h : w.Has (l.prod (b.slots.prod i.slots))) : w'.wire b i ≤ w.wire b i

/-- Mint copies on a previously unstocked port with no toll. -/
structure Mint (w w' : P.Wallet) (t : P.Port) (hero : Bool) (n : ℕ) : Prop where
  source : t.stamp.source = none
  hero : t.stamp.hero = hero
  fresh : w.shelf t = 0
  copies : n ≤ w'.shelf t

/-- Warm-up block per hot place. -/
abbrev Warm (P : Palette) := ∀ v : P.K.V, Block P.W.Sym (P.K.ports (some v))

abbrev back (ws : Warm P) : (v : Option P.K.V) → Block P.W.Sym (P.K.ports v)
  | none => .nil
  | some v => ws v

/-- Block price after masking, as marginal in presence of warm-up. -/
def quotes (w : P.Wallet) (ws : Warm P) (m : P.Mask) (v : Option P.K.V)
    (A : Block P.C.tokens.Sym (P.K.ports v)) : ℝ :=
  w.q.cost v ((back ws v).prod (A.map m.play)) - w.q.cost v (back ws v)

end Wallet

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Bank -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

/-- Batch many splits into one split. -/
abbrev Bundle.fuse {g : Grid} {C : Catalog g} {ι : Type} [Fintype ι] {K I : ι → Shape g}
    (b : ∀ j, Bundle C ((K j).prod (I j))) : Bundle C ((Shape.pi K).prod (Shape.pi I)) :=
  (Bundle.pi b).turn {
    toFun v := (fun j => (v j).1, fun j => (v j).2)
    invFun v j := (v.1 j, v.2 j)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

abbrev Block.copies {W : Type*} {α : W → Type} {P : Ports}
    (A : Block α P) (n : ℕ) :=
  Block.pi fun _ : Fin n => A

end OAI.NumberTheory.EllipticRank.Gems

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Wallet

variable {K I : Shape P.g}

/-- The production block for kernel or image. -/
abbrev blueprint (x : Bundle P.W (K.prod I)) (img : Bool) : Cold P :=
  x.proj (if img then -1 else 0) (if img then 0 else 1)

/-- Shortfall for last two copies in a batch (`n ≥ 2`):
price contribution compared with twice the single price. -/
def loss (w : P.Wallet) (A : Cold P) (n : ℕ) : ℝ := max 0
  (w.cold (A.copies (n-2)) + 2 * w.cold A - w.cold (A.copies n))

/-- Production error budget before fees. -/
def fines (w : P.Wallet) (x : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) : ℝ :=
  (P.s.G : ℝ) * (w.loss (blueprint x img) n + we x + P.s.dust)

/-- Production specification. Consume copies of split input and mint copies
at kernel (`img = false`) or image (`true`). Give rate in terms of pre-move prices;
after move, correlate output with a further input copy. -/
structure Production (w : P.Wallet) (x : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ)
    (w' : P.Wallet) (s : P.Stamp) : Prop where
  move : w.Move ((blueprint x img).copies n).slots w'
  mint : w.Mint w' ⟨if img then I else K,s⟩ false n
  rate : s.rate = if img then w.q.proj x else wr x - w.q.proj x
  err : s.err ≤ w.fines x img n
  kernel (h : img = false) :
    w'.q.minusK x (s.one K) ≤ wr x + w.fines x img n + P.s.G * P.s.fee (K.prod I).vol
  image (h : img = true) :
    w'.q.minusI (s.one I) x ≤ s.rate + w.fines x img n + P.s.G * P.s.fee (K.prod I).vol
  wire (h : img = true) :
    w'.wire x (s.one I) ≤ s.rate + w.fines x img n + P.s.G * P.s.fee (K.prod I).vol

/-- Execute a split, consuming `a`, earning its rebate up to fees and
minting one position on the same shape. Compare against reference split with
input `b`, kernel `k` and image `i`. Bound how output mismatch can grow from
input mismatch; comparison uses one alternative move. -/
structure Execution (w : P.Wallet) (a b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) (w' alt : P.Wallet) (s : P.Stamp) : Prop where
  move : w.Move a.slots w'
  mint : w.Mint w' ⟨K.prod I, s⟩ true 1
  rate : s.rate = wr a
  err : s.err ≤ we a + P.s.G * P.s.fee (K.prod I).vol
  spent :
    w'.spent ≤ w.spent + a.slots.total toll - w.q.rebate P.s.B a +
      P.s.G * P.s.fee (K.prod I).vol
  second : w.Move (a.slots.prod (k.prod i).slots) alt
  diff :
    w'.q.diff (s.one (K.prod I)) (k.prod i) ≤
    w.q.diff a b + (w.q.minusK b k - wr b) + w.wire b i - alt.q.proj b +
    P.s.G * (we a + we b + we k + we i + P.s.fee (K.prod I).vol)

end Wallet

open Wallet

/-- Laws at one wallet. -/
structure Wallet.Sound (E : P.Extra) (w : P.Wallet) : Prop where
  spent : 0 ≤ w.spent
  ink : 0 ≤ w.ink
  invariant : w.q.Invariant
  core (c : Ctx P.W.Sym) (hc : w.Has c.toSlotList) : w.q.LocalCore c
  noop (v : Option P.K.V) (A : Block P.W.Sym (P.K.ports v)) (c : Ctx P.W.Sym)
      (h : w.Has (A.prod (.noop c)).slots) :
    w.q.cost v (A.prod (.noop c)) = w.q.cost v A
  rate (s : P.W.Slot) (hs : w.Has (.single s)) (t : ℝ) (ht : |t| ≤ 1) :
    w.cold ⟨.single P.W.Sym s, fun _ => t, 0⟩ ≤ t * wrate s + werr s
  cap (t : P.Port) (h : w.Has (.single (.key t))) : w.q.rkey t ≤ t.shape.vol

  /-- Diagonal absorption bound (entropy of difference of two copies at most rate + errors). -/
  diag (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
      (has : w.Has (.ofFamily fun _ : Fin 3 => .key t)) :
    w.q.diff (.single P.W t) (.single P.W t) ≤
    t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol)

  wire_nil {K : Shape P.g} (b : Bundle P.W (K.prod (.empty _))) (h : w.Has b.slots) :
    w.wire b (.nil _) ≤ 0

  wire_pi {J : Type} [Fintype J] {K I : J → Shape P.g}
      (b : ∀ j, Bundle P.W ((K j).prod (I j))) (i : ∀ j, Bundle P.W (I j))
      (h : w.Has ((Bundle.fuse b).slots.prod (Bundle.pi i).slots)) :
    w.wire (.fuse b) (.pi i) ≤ ∑ j, w.wire (b j) (i j)

  /-- Global cash conservation at a target with no fresh ports. -/
  cash (b : P.Bill) (length : (b.coupons.size : ℝ) ≤ P.s.H) (ink : w.ink ≤ P.s.H)
      (held : b.target.l.All fun k => ¬ k.Native) (has : w.Has b.target.slots) :
    P.s.L * w.q.full b.target -
    2 * P.s.L * b.ticket.ask P.supply w.q b.target - b.ticket.S - b.fee ≤ w.spent

  /-- Extra price laws must hold when quotes agree, say with one active arena.
  This can be used to carry realization and evaluation data. -/
  honors (m : P.Menu) (μ : P.Mask) (ws : Warm P) (p : P.Table) (ink : w.ink ≤ P.s.H)
      (small : ∀ v, ((ws v).slots.size : ℝ) ≤ P.s.H)
      (has : ∀ v l, m.fits l →
        w.Has ((back ws v).slots.prod (l.map μ.play.slot)))
      (agrees : ∀ v (A : Block _ _), m.fits A.slots →
        p.cost v A = w.quotes ws μ v A) : p ∈ E m

/-- Bank interface: wallet laws and local existence of moves within good states.
Peel (cold price bound); produce reference stocks for a split; execute a split. -/
structure Bank (E : P.Extra) where
  good : P.Wallet → Prop
  start : ∃ w, good w ∧ w.ink = 0 ∧ w.spent = 0
  sound {w} : good w → Sound E w
  /-- Peel `A`; exposes cold prices after conditioning on that block. -/
  peel {w} (hw : good w) (A B : Cold P) (h : w.Has (A.prod B).slots) :
    ∃ w', good w' ∧ w.Move A.slots w' ∧
      w.cold A + w'.cold B ≤ w.cold (A.prod B)
  produce {w} (hw : good w) {K I : Shape P.g} (x : Bundle P.W (K.prod I))
      (img : Bool) (n : ℕ) (hn : 2 ≤ n)
      (size : (K.prod I).vol ≤ P.s.M)
      (nh : x.l.All fun t => t.stamp.hero = false)
      (has : w.Has ((blueprint x img).copies (n+2)).slots) :
    ∃ w' s, good w' ∧ Production w x img n w' s
  execute {w} (hw : good w) {K I : Shape P.g} (a b : Bundle P.W (K.prod I))
      (k : Bundle P.W K) (i : Bundle P.W I) (size : (K.prod I).vol ≤ P.s.H / 4)
      (has : w.Has ((a.prod (k.prod i)).slots.prod b.slots)) :
    ∃ w' alt s, good w' ∧ good alt ∧ Execution w a b k i w' alt s

/- Inventory deliverable is `Contract E` from a `Bank E`. -/

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Spine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable [Fintype ι]

namespace SlotList

variable (f : W → W')

theorem ofFamily_congr {x y : ι → W} (h : ∀ i, x i = y i) :
    ofFamily x = ofFamily y :=
  congrArg ofFamily (funext h)

theorem map_nil : (nil W).map f = nil _ :=
  ofFamily_congr fun i => Empty.elim i

theorem map_single (w : W) : (single w).map f = single (f w) := rfl

theorem map_prod (l m : SlotList W) :
    (l.prod m).map f = (l.map f).prod (m.map f) :=
  ofFamily_congr (by rintro (_|_) <;> rfl)

theorem map_pi (l : ι → SlotList W) :
    (pi l).map f = pi (fun i => (l i).map f) := rfl

theorem map_map {V : Type*} (g : W' → V) (l : SlotList W) :
    (l.map f).map g = l.map (fun w => g (f w)) := rfl

theorem map_congr {f g : W → W'} {l : SlotList W} (h : l.All fun w => f w = g w) :
    l.map f = l.map g := ofFamily_congr h

theorem slots_ctx (l : SlotList W) : (l.ctx α).toSlotList = l := rfl

end SlotList

namespace Ctx

theorem slots_single (w : W) : (single α w).toSlotList = .single w := rfl

theorem slots_ofFamily (t : ι → W) :
    (ofFamily α t).toSlotList = .ofFamily t := rfl

theorem slots_prod (c d : Ctx α) :
    (c.prod d).toSlotList = c.toSlotList.prod d.toSlotList := rfl

theorem slots_pi (t : ι → Ctx α) :
    (pi t).toSlotList = .pi (fun i => (t i).toSlotList) := rfl

end Ctx

theorem Rename.slots_ctx (ρ : Rename α β) (c : Ctx α) :
    (ρ.ctx c).toSlotList = c.toSlotList.map ρ.slot := rfl

variable {P : Ports}

namespace Block

theorem slots_nil : (nil : Block α P).slots = .nil _ := rfl

theorem slots_noop (c : Ctx α) :
    (noop (P := P) c).slots = c.toSlotList := rfl

theorem slots_mk (c : Ctx α) (s) (t : Test P c.Ω) :
    (mk c s t).slots = c.toSlotList := rfl

theorem slots_prod (A B : Block α P) :
    (A.prod B).slots = A.slots.prod B.slots := rfl

theorem slots_pi (A : ι → Block α P) :
    (pi A).slots = .pi (fun i => (A i).slots) := rfl

theorem slots_map (ρ : Rename α β) (A : Block α P) :
    (A.map ρ).slots = A.slots.map ρ.slot := rfl

theorem slots_c (A : Block α P) : A.c.toSlotList = A.slots := rfl

end Block

variable {g : Grid} {X Y : Shape g} {C : Catalog g}

namespace Bundle

variable (x : Bundle C X)

theorem slots_eq : x.slots = x.l.map .key := rfl

theorem l_prod (y : Bundle C Y) : (x.prod y).l = x.l.prod y.l := rfl

theorem l_pi {Z : ι → Shape g} (z : ∀ i, Bundle C (Z i)) :
    (pi z).l = .pi (fun i => (z i).l) := rfl

theorem l_single (k : C.Key) : (single C k).l = .single k := rfl

theorem l_nil : (nil C).l = .nil _ := rfl

theorem l_turn (e : X.Iso Y) : (x.turn e).l = x.l := rfl

theorem slots_ctx : x.ctx.toSlotList = x.slots := rfl

theorem slots_proj (b : Bundle C (X.prod Y)) (s d : ℝ) :
    (b.proj (P := P) s d).slots = b.slots := rfl

theorem slots_read {Λ : Type} (d : ℝ) (f : X.Label → Λ) :
    (x.read (P := P) d f).slots = x.slots := rfl

theorem slots_prod (y : Bundle C Y) :
    (x.prod y).slots = x.slots.prod y.slots := SlotList.map_prod ..

theorem slots_pi {Z : ι → Shape g} (z : ∀ i, Bundle C (Z i)) :
    (pi z).slots = .pi (fun i => (z i).slots) := rfl

end Bundle

theorem SlotList.l_wrap (l : SlotList C.Key) : (l.wrap C).l = l := rfl

theorem Catalog.Fork.l_input {C : Catalog.{0,0} g} (f : C.Fork) :
    f.input.l = f.src := rfl

theorem Catalog.Slot.all_key (k : C.Key) (p : C.Key → Prop) :
    Catalog.Slot.All p (.key k) ↔ p k := .rfl

theorem Catalog.Slot.all_aux (a : C.Aux) (p : C.Key → Prop) :
    Catalog.Slot.All p (.aux a) := trivial

-- Check normalization
example (x : Bundle C X) (k : C.Key) :
    ((x.prod (.single C k)).proj (P := P) 0 1).slots.size = x.l.size + 1 := by
  simp only [Bundle.slots_proj,Bundle.slots_eq,Bundle.l_prod,Bundle.l_single,SlotList.size_map,SlotList.size_prod,SlotList.size_single]

example (x : Bundle C X) (y : Bundle C Y) (f : C.Slot → ℝ) :
    (x.prod y).ctx.toSlotList.total f = x.slots.total f + y.slots.total f := by
  simp only [Bundle.slots_ctx,Bundle.slots_prod,SlotList.total_prod]

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_WalletSlots -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {α : Shape P.g}

theorem Port.Native.hero {t : P.Port} (h : t.Native) : t.stamp.hero = false := by
  obtain ⟨_,rfl⟩ := h; rfl

theorem Port.not_native_of_source {t : P.Port} (h : t.stamp.source = none) :
    ¬ t.Native := by rintro ⟨_,rfl⟩; cases h

theorem Stamp.l_one (s : P.Stamp) :
    (s.one α).l = .single ⟨α,s⟩ := rfl

theorem Mask.l_portfolio (m : P.Mask) (x : Bundle P.C.tokens α) :
    (m.portfolio x).l = x.l.map m.port := rfl

theorem Mask.slots_portfolio (m : P.Mask) (x : Bundle P.C.tokens α) :
    (m.portfolio x).slots = x.slots.map m.play.slot := rfl

theorem Mask.slot_key (m : P.Mask) (t : P.C.Tok) :
    m.play.slot (.key t) = .key (m.port t) := rfl

theorem Mask.slot_aux (m : P.Mask) (a : P.C.Aux) :
    m.play.slot (.aux a) = .aux a := rfl

theorem supply_key (k : P.C.Key) :
    P.supply.slot (.key k) = .key (P.supplier k) := rfl

theorem supply_aux (a : P.C.Aux) :
    P.supply.slot (.aux a) = .aux a := rfl

theorem Mask.port_seed (m : P.Mask) (k : P.C.Key) :
    m.port (.seed k) = P.supplier k := by unfold port; rw [m.seed]

theorem Mask.seed_native (m : P.Mask) (k : P.C.Key) : (m.port (.seed k)).Native :=
  ⟨k,m.port_seed k⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette

namespace OAI.NumberTheory.EllipticRank.Gems

theorem Bundle.l_fuse {g : Grid} {C : Catalog g} {ι : Type}
    [Fintype ι] {K I : ι → Shape g}
    (b : ∀ j, Bundle C ((K j).prod (I j))) :
    (fuse b).l = .pi (fun j => (b j).l) := rfl

theorem Block.slots_copies {W : Type*} {α : W → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
    (A : Block α P) (n : ℕ) :
    (A.copies n).slots = .pi (fun _ : Fin n => A.slots) := rfl

end OAI.NumberTheory.EllipticRank.Gems

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open Gems
variable {P : Palette} {l l' : P.Lot} {w : P.Wallet}

open scoped Classical

theorem needs_prod (l l' : P.Lot) (k : P.Port) :
    needs (l.prod l') k = needs l k + needs l' k := SlotList.total_prod ..

theorem needs_pi {ι : Type} [Fintype ι] (x : ι → P.Lot) (k : P.Port) :
    needs (.pi x) k = ∑ i, needs (x i) k := SlotList.total_pi ..

theorem needs_nil (k : P.Port) : needs (.nil _) k = 0 :=
  SlotList.total_nil _

theorem needs_single (s : P.W.Slot) (k : P.Port) :
    needs (.single s) k = (if s = .key k then 1 else 0) :=
  SlotList.total_single ..

theorem needs_count (l : P.Lot) (k : P.Port) :
    needs l k = l.bag.count (.key k) := by
  unfold needs
  rw [SlotList.total_bag]
  generalize l.bag = b
  induction b using Multiset.induction_on with
  | empty => simp
  | @cons s b ih =>
    by_cases h : s = .key k
    · simp [h,ih,Nat.add_comm]
    · simp [h,Ne.symm h,ih]

theorem needs_pos {k : P.Port} : 0 < needs l k ↔ (Catalog.Slot.key k) ∈ l.bag := by
  rw [needs_count, Multiset.count_pos]

theorem needs_mono (h : l.bag ≤ l'.bag) (k : P.Port) :
    needs l k ≤ needs l' k := by
  rw [needs_count,needs_count]
  exact Multiset.count_le_of_le _ h

theorem needs_le_size (l : P.Lot) (k : P.Port) : needs l k ≤ l.size := by
  rw [needs_count,← SlotList.card_bag]
  exact Multiset.count_le_card ..

theorem needs_all {p : P.Port → Prop}
    (hall : l.All (Catalog.Slot.All p)) {k : P.Port} (h : 0 < needs l k) : p k :=
  (l.all_bag _).mp hall _ (needs_pos.mp h)

theorem Has.sub (h : w.Has l) (le : l'.bag ≤ l.bag) : w.Has l' :=
  fun k nk => (needs_mono le k).trans (h k nk)

theorem Has.of_bag (h : w.Has l) (e : l'.bag = l.bag) : w.Has l' := h.sub e.le

theorem has_nil (w : P.Wallet) : w.Has (.nil _) :=
  fun k _ => by simp [needs_nil]

theorem Has.left (h : w.Has (l.prod l')) : w.Has l :=
  h.sub (by rw [SlotList.bag_prod]; exact le_self_add)

theorem Has.right (h : w.Has (l.prod l')) : w.Has l' :=
  h.sub (by rw [SlotList.bag_prod]; exact le_add_self)

theorem Has.swap (h : w.Has (l.prod l')) : w.Has (l'.prod l) :=
  h.of_bag (by rw [SlotList.bag_prod,SlotList.bag_prod,add_comm])

/-- Combine availabilities disjoint on non-original ports. -/
theorem Has.combine (h : w.Has l) (h' : w.Has l')
    (sep : ∀ k : P.Port, ¬ k.Native → 0 < needs l k → 0 < needs l' k → False) :
    w.Has (l.prod l') := by
  intro k nk
  rw [needs_prod]
  specialize h k nk; specialize h' k nk; specialize sep k nk
  by_contra! hf
  exact sep (by omega) (by omega)

theorem has_native (w : P.Wallet) (n : l.All (Catalog.Slot.All Port.Native)) :
    w.Has l :=
  fun _ nk => le_of_not_gt fun hn => nk (needs_all n (Nat.zero_le _ |>.trans_lt hn))

theorem Has.withNative (h : w.Has l) (n : l'.All (Catalog.Slot.All Port.Native)) :
    w.Has (l.prod l') :=
  h.combine (w.has_native n) (fun _ nk _ hn => nk (needs_all n hn))

theorem supply_native (x : SlotList P.C.Slot) :
    (x.map P.supply.slot).All (Catalog.Slot.All Port.Native) := by
  intro i
  change Catalog.Slot.All Port.Native (P.supply.slot (x.slot i))
  cases x.slot i
  · exact ⟨_,rfl⟩
  · trivial

theorem Has.fresh (h : w.Has l) (x : SlotList P.C.Slot) :
    w.Has (l.prod (x.map P.supply.slot)) :=
  h.withNative (supply_native x)

theorem Has.slot (h : w.Has l) (i : l.I) :
    w.Has (.single (l.slot i)) :=
  h.sub (by rw [SlotList.bag_single]; exact Multiset.singleton_le.mpr (l.slot_mem i))

/-- Lots available in addition to move inputs remain available. -/
theorem Move.survive {w' : P.Wallet} (h : w.Move l w') (use : w.Has (l.prod l')) :
    w'.Has l' := by
  intro k nk
  have u := use k nk
  rw [needs_prod] at u
  have := h.shelf k
  omega

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Quote_Mix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open scoped BigOperators

/-- Mix two points. -/
structure Blend where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a + b = 1

namespace Blend

variable (m : Blend) {X : Type*} [AddCommMonoid X] [Module ℝ X]

abbrev of (x y : X) : X := m.a • x + m.b • y

theorem mem {s : Set X} {x y : X} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) :
    m.of x y ∈ s :=
  hs hx hy m.left m.right m.sum

omit m in
theorem convex (p : X → Prop) (c : ∀ (m : Blend) {x y}, p x → p y → p (m.of x y)) :
    Convex ℝ {x | p x} :=
  fun _ hx _ hy _ _ a b e => c ⟨_,_,a,b,e⟩ hx hy

/-- Predicate that z blends x,y; `do_blend` tactic for affine expressions. -/
def Mix (x y z : ℝ) : Prop := z = m.a * x + m.b * y

variable {x y z u v w : ℝ}

theorem eq (hx : x = u) (hy : y = v) (h : m.Mix x y z) (g : m.Mix u v w) :
    z = w := by
  rw [h,g,hx,hy]

theorem le (hx : x ≤ u) (hy : y ≤ v) (h : m.Mix x y z) (g : m.Mix u v w) :
    z ≤ w := by
  rw [h,g]
  exact add_le_add (mul_le_mul_of_nonneg_left hx m.left) (mul_le_mul_of_nonneg_left hy m.right)

variable {m}

theorem const (x : ℝ) : m.Mix x x x := by
  rw [Mix, ← add_mul,m.sum,one_mul]

theorem val {x y : ℝ} : m.Mix x y (m.a * x + m.b * y) := rfl

theorem neg (h : m.Mix x y z) : m.Mix (-x) (-y) (-z) := by
  rw [h,Mix]; ring

theorem add (h : m.Mix x y z) (g : m.Mix u v w) :
    m.Mix (x + u) (y + v) (z + w) := by
  rw [h,g,Mix]; ring

theorem sub (h : m.Mix x y z) (g : m.Mix u v w) :
    m.Mix (x - u) (y - v) (z - w) := by
  rw [h,g,Mix]; ring

theorem mul (h : m.Mix x y z) :
    m.Mix (u * x) (u * y) (u * z) := by
  rw [h,Mix]; ring

theorem div (h : m.Mix x y z) :
    m.Mix (x / u) (y / u) (z / u) := by
  rw [h,Mix]; ring

theorem total {ι : Type*} [Fintype ι] {f g h : ι → ℝ} (hyp : ∀ i, m.Mix (f i) (g i) (h i)) :
    m.Mix (∑ i, f i) (∑ i, g i) (∑ i, h i) := by
  rw [Mix,Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => hyp i)

theorem avg {ι : Type*} [Fintype ι] {f g h : ι → ℝ} (hyp : ∀ i, m.Mix (f i) (g i) (h i)) :
    m.Mix (𝔼 i, f i) (𝔼 i, g i) (𝔼 i, h i) := by
  rw [Mix,Finset.mul_expect,Finset.mul_expect, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl (fun i _ => hyp i)

variable (m)

theorem abs (hx : |x| ≤ u) (hy : |y| ≤ v) (h : m.Mix x y z) (g : m.Mix u v w) :
    |z| ≤ w :=
  abs_le.mpr ⟨m.le (abs_le.mp hx).1 (abs_le.mp hy).1 (neg g) h,
    m.le (abs_le.mp hx).2 (abs_le.mp hy).2 h g⟩

end Blend

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Reindex -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Ctx.Reindex

variable {c d e f : Ctx α}

/-- The symbol with its slot attached. -/
def cell (c : Ctx α) (i : c.I) (x : c.Ω) : Sigma α := ⟨_,c.sym i x⟩

theorem cast_iff {s t : W} (h : s = t) (x : α s) (y : α t) :
    cast (congrArg α h) x = y ↔ (⟨s,x⟩ : Sigma α) = ⟨t,y⟩ := by
  subst t; simp

theorem cell_eq (r : Reindex c d) (i : c.I) (x : c.Ω) :
    cell c i x = cell d (r.a i) (r.b x) :=
  (cast_iff (r.ha i) _ _).mp (r.hb i x)

/-- Build reindexing; use sigma equality instead of casts. -/
def ofCell (a : c.I ≃ d.I) (b : c.Ω ≃ d.Ω)
    (ha : ∀ i, c.slot i = d.slot (a i))
    (hb : ∀ i x, cell c i x = cell d (a i) (b x)) :
    Reindex c d :=
  ⟨a,b,ha,fun i x => (cast_iff (ha i) _ _).mpr (hb i x)⟩

def refl (c : Ctx α) : Reindex c c :=
  ⟨.refl _,.refl _,fun _ => rfl,fun _ _ => rfl⟩

def trans (r : Reindex c d) (s : Reindex d e) : Reindex c e :=
  ofCell (r.a.trans s.a) (r.b.trans s.b)
    (fun i => (r.ha i).trans (s.ha _))
    (fun i x => (r.cell_eq i x).trans (s.cell_eq ..))

def symm (r : Reindex c d) : Reindex d c :=
  ofCell r.a.symm r.b.symm
    (fun i => by rw [r.ha,r.a.apply_symm_apply])
    (fun i x => by rw [r.cell_eq,r.a.apply_symm_apply,r.b.apply_symm_apply])

def prod (r : Reindex c d) (s : Reindex e f) : Reindex (c.prod e) (d.prod f) :=
  ofCell (Equiv.sumCongr r.a s.a) (Equiv.prodCongr r.b s.b)
    (by rintro (i|j); exact r.ha i; exact s.ha j)
    (by rintro (i|j) x; exact r.cell_eq i x.1; exact s.cell_eq j x.2)

def pi [Fintype ι] {c d : ι → Ctx α} (r : ∀ j, Reindex (c j) (d j)) :
    Reindex (Ctx.pi c) (Ctx.pi d) :=
  ofCell (Equiv.sigmaCongrRight fun j => (r j).a) (Equiv.piCongrRight fun j => (r j).b)
    (fun i => (r i.1).ha i.2)
    (fun i x => (r i.1).cell_eq i.2 (x i.1))

def map (ρ : Rename α β) (r : Reindex c d) :
    Reindex (ρ.ctx c) (ρ.ctx d) :=
  ofCell r.a r.b
    (fun i => congrArg ρ.slot (r.ha i))
    (fun i x => congrArg
      (fun z : Sigma α => (⟨_,ρ.alphabet z.1 z.2⟩ : Sigma β))
      (r.cell_eq i x))

theorem bag (r : Reindex c d) : c.toSlotList.bag = d.toSlotList.bag :=
  (SlotList.bag_eq_iff ..).mpr ⟨r.a,r.ha⟩

end Ctx.Reindex
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Same -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

namespace Block

/-- Equivalence preserving price (`Same.cost`, assuming table invariance):
reindex context, match starts exactly, compare payloads both ways. -/
def Same (A B : Block α P) : Prop :=
  ∃ r : Ctx.Reindex A.c B.c, (∀ i, A.s i = B.s (r.a i)) ∧
    AntisymmRel (· ≤ ·) A.t (B.t.pull r.b)

namespace Same

variable {A B C D : Block α P}

theorem of_eq (r : Ctx.Reindex A.c B.c)
    (hs : ∀ i, A.s i = B.s (r.a i)) (ht : A.t = B.t.pull r.b) : Same A B :=
  ⟨r,hs,ht.le,ht.ge⟩

theorem refl (A : Block α P) : Same A A :=
  of_eq (.refl _) (fun _ => rfl) (Test.pull_id A.t).symm

theorem symm (h : Same A B) : Same B A := by
  obtain ⟨r,s,t⟩ := h
  refine ⟨r.symm,?_,?_⟩
  · intro i
    exact (show A.s (r.a.symm i) = B.s i by rw [s,r.a.apply_symm_apply]).symm
  · have h := And.intro (Test.pull_mono t.2 r.b.symm) (Test.pull_mono t.1 r.b.symm)
    rw [Test.pull_pull, show r.b ∘ r.b.symm = id from funext (fun _ => r.b.apply_symm_apply _),
      Test.pull_id] at h
    exact h

theorem trans (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨r,s,t⟩ := h
  obtain ⟨r',s',t'⟩ := k
  refine ⟨r.trans r',fun i => (s i).trans (s' _),t.trans ?_⟩

  have h := And.intro (Test.pull_mono t'.1 r.b) (Test.pull_mono t'.2 r.b)
  rw [Test.pull_pull] at h
  exact h

theorem prod (h : Same A B) (k : Same C D) :
    Same (A.prod C) (B.prod D) := by
  obtain ⟨r,s,t⟩ := h
  obtain ⟨r',s',t'⟩ := k
  refine ⟨r.prod r',?_,?_⟩
  · rintro (i|i); exact s i; exact s' i
  · have h : AntisymmRel (· ≤ ·)
          (A.t.pull Prod.fst + C.t.pull Prod.snd)
          (((B.t.pull Prod.fst) + D.t.pull Prod.snd).pull (r.b.prodCongr r'.b)) := by
      rw [Test.add_pull, Test.pull_pull, Test.pull_pull]
      change AntisymmRel (· ≤ ·) _ (B.t.pull (r.b ∘ Prod.fst) + D.t.pull (r'.b ∘ Prod.snd))
      rw [← Test.pull_pull, ← Test.pull_pull]
      exact ⟨add_le_add (Test.pull_mono t.1 _) (Test.pull_mono t'.1 _), add_le_add (Test.pull_mono t.2 _) (Test.pull_mono t'.2 _)⟩
    exact h

theorem map (h : Same A B) (ρ : Rename α β) :
    Same (A.map ρ) (B.map ρ) := by
  obtain ⟨r,s,t⟩ := h
  exact ⟨r.map ρ,s,t⟩

theorem bag (h : Same A B) : A.slots.bag = B.slots.bag :=
  h.elim fun r _ => r.bag

theorem size (h : Same A B) : A.slots.size = B.slots.size := by
  simpa only [SlotList.card_bag] using congrArg Multiset.card h.bag

theorem cost {K : Clock} {v} {A B : Block α (K.ports v)}
    (h : Same A B) {p : Db α K} (hp : p.Invariant) :
    p.cost v A = p.cost v B := by
  obtain ⟨r,s,t⟩ := h
  unfold Db.cost
  rw [← hp.reindex r, (show A.s = B.s ∘ r.a from funext s)]
  exact le_antisymm (hp.mono _ _ (add_le_add le_rfl t.1)) (hp.mono _ _ (add_le_add le_rfl t.2))

end Same

theorem prod_comm (A B : Block α P) :
    Same (A.prod B) (B.prod A) := by
  refine Same.of_eq
    ⟨Equiv.sumComm A.c.I B.c.I, Equiv.prodComm A.c.Ω B.c.Ω,
     by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩
    (by rintro (_|_) <;> rfl) ?_
  change A.t.pull Prod.fst + B.t.pull Prod.snd =
    (B.t.pull Prod.fst + A.t.pull Prod.snd).pull Prod.swap
  rw [Test.add_pull, Test.pull_pull, Test.pull_pull]
  exact add_comm ..

theorem prod_assoc (A B C : Block α P) :
    Same ((A.prod B).prod C) (A.prod (B.prod C)) := by
  refine Same.of_eq
    ⟨Equiv.sumAssoc A.c.I B.c.I C.c.I, Equiv.prodAssoc A.c.Ω B.c.Ω C.c.Ω,
     by rintro ((_|_)|_) <;> rfl, by rintro ((_|_)|_) x <;> rfl⟩
    (by rintro ((_|_)|_) <;> rfl) ?_
  change (A.t.pull Prod.fst + B.t.pull Prod.snd).pull Prod.fst + C.t.pull Prod.snd =
    (A.t.pull Prod.fst + (B.t.pull Prod.fst + C.t.pull Prod.snd).pull Prod.snd).pull
      (Equiv.prodAssoc _ _ _)
  simp only [Test.add_pull,Test.pull_pull]
  exact add_assoc ..

local instance : Unique (nil : Block α P).c.Ω :=
  ⟨⟨fun i => Empty.elim i⟩,fun _ => funext fun i => Empty.elim i⟩

theorem prod_nil (A : Block α P) : Same (A.prod .nil) A := by
  let Ω := (nil : Block α P).c.Ω
  let e : A.c.Ω × Ω ≃ A.c.Ω :=
    ⟨Prod.fst, fun x => (x,default),
      fun _ => Prod.ext rfl (Subsingleton.elim ..), fun _ => rfl⟩
  refine Same.of_eq
    ⟨Equiv.sumEmpty A.c.I Empty,e,
      by rintro (_|i); rfl; exact Empty.elim i,
      by rintro (_|i) x; rfl; exact Empty.elim i⟩
    (by rintro (_|i); rfl; exact Empty.elim i) ?_
  exact add_zero (A.t.pull (Prod.fst : A.c.Ω × Ω → _))

theorem nil_prod (A : Block α P) : Same (nil.prod A) A :=
  (prod_comm ..).trans (prod_nil ..)

end Block
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Pile -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

variable (α P) in
def Block.modSame : Setoid (Block α P) :=
  ⟨Same,⟨Same.refl,Same.symm,Same.trans⟩⟩

variable (α P) in
/-- Juxtapositions modulo `Block.Same`. -/
def Pile := Quotient (Block.modSame α P)

/-- Pass to the monoid of juxtapositions. -/
def Block.pile (A : Block α P) : Pile α P := Quotient.mk _ A

theorem Block.pile_eq {A B : Block α P} : A.pile = B.pile ↔ A.Same B :=
  ⟨Quotient.exact,@Quotient.sound _ (Block.modSame α P) A B⟩

namespace Pile

theorem induction {motive : Pile α P → Prop}
    (x : Pile α P) (h : ∀ A, motive (Block.pile A)) : motive x :=
  Quotient.inductionOn x h

def out (x : Pile α P) : Block α P := Quotient.out x

@[simp] theorem pile_out (x : Pile α P) : x.out.pile = x := Quotient.out_eq x

instance : Zero (Pile α P) := ⟨Block.nil.pile⟩

instance : Add (Pile α P) :=
  ⟨Quotient.lift₂ (fun A B => (A.prod B).pile)
    fun _ _ _ _ h k => Block.pile_eq.mpr (Block.Same.prod h k)⟩

instance : AddCommMonoid (Pile α P) := {
  zero_add x := by
    rw [← pile_out x]
    exact Block.pile_eq.mpr (Block.nil_prod x.out)
  , add_zero x := by
    rw [← pile_out x]
    exact Block.pile_eq.mpr (Block.prod_nil x.out)
  , add_comm x y := by
    rw [← pile_out x, ← pile_out y]
    exact Block.pile_eq.mpr (Block.prod_comm x.out y.out)
  , add_assoc x y z := by
    rw [← pile_out x, ← pile_out y, ← pile_out z]
    exact Block.pile_eq.mpr (Block.prod_assoc x.out y.out z.out)
  nsmul := nsmulRec
}

end Pile

namespace Block

@[simp] theorem nil_pile : (nil : Block α P).pile = 0 := rfl

@[simp] theorem prod_pile (A B : Block α P) : (A.prod B).pile = A.pile+B.pile := rfl

/-- Equivalence splitting off a sigma index. -/
def splitEquiv [DecidableEq ι] (I : ι → Type) (j : ι) :
    (Σ i, I i) ≃ I j ⊕ (Σ i : {i // i ≠ j}, I i) where
  toFun p := if h : p.1 = j then Sum.inl (h ▸ p.2) else Sum.inr ⟨⟨p.1,h⟩,p.2⟩
  invFun := Sum.elim (Sigma.mk j) fun p => ⟨p.1,p.2⟩
  left_inv := by
    rintro ⟨i,x⟩
    by_cases h : i = j
    · subst i; simp
    · simp [h]
  right_inv := by
    rintro (x|⟨⟨i,h⟩,x⟩)
    · simp
    · simp [h]

variable [Fintype ι]

/-- Split one block from an indexed juxtaposition. -/
theorem split [DecidableEq ι] (A : ι → Block α P) (j : ι) :
    Same (pi A) ((A j).prod (pi (fun i : {i // i ≠ j} => A i))) := by
  let e := splitEquiv (fun i => (A i).c.I) j
  let f := Equiv.piSplitAt j (fun i => (A i).c.Ω)

  let C := (pi A).c
  let B := ((A j).prod (pi (fun i : {i // i ≠ j} => A i)))
  have slots (i : B.c.I) : C.slot (e.symm i) = B.c.slot i := by cases i <;> rfl
  have cells (i : B.c.I) (x : C.Ω) :
      Ctx.Reindex.cell C (e.symm i) x = Ctx.Reindex.cell B.c i (f x) := by cases i <;> rfl
  have starts (i : B.c.I) : (pi A).s (e.symm i) = B.s i := by cases i <;> rfl
  let e' : C.I ≃ B.c.I := e
  change Same (pi A) B
  let r : C.Reindex B.c := .ofCell e' f
    (fun i => (show C.slot i = C.slot (e'.symm (e' i)) by rw [e'.symm_apply_apply]).trans (slots _))
    (fun i x => by
      have h : Ctx.Reindex.cell C (e'.symm (e' i)) x =
          Ctx.Reindex.cell B.c (e' i) (f x) := cells _ _
      rwa [e'.symm_apply_apply] at h)
  refine Same.of_eq r (fun i => ?_) ?_
  · have h : (pi A).s (e'.symm (e' i)) = B.s (e' i) := starts _
    rwa [e'.symm_apply_apply] at h
  · change (∑ i, (A i).t.pull (fun x : (∀ i, (A i).c.Ω) => x i)) =
        ((A j).t.pull Prod.fst + (∑ i : {i // i ≠ j}, (A i).t.pull
          (fun x : (∀ i : {i // i ≠ j}, (A i).c.Ω) => x i)).pull Prod.snd).pull f

    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, Test.add_pull,Test.pull_pull,Test.pull_pull,Test.sum_pull]
    simp only [Test.pull_pull]
    rfl

theorem pi_empty [IsEmpty ι] (A : ι → Block α P) : Same (pi A) nil := by
  let C := (pi A).c
  let D := (nil : Block α P).c
  have : IsEmpty C.I := ⟨fun i => isEmptyElim i.1⟩
  have : IsEmpty D.I := inferInstanceAs (IsEmpty Empty)
  let e : C.Ω ≃ D.Ω := {
    toFun _ i := Empty.elim i
    invFun _ i := isEmptyElim i
    left_inv _ := funext (fun i => isEmptyElim i)
    right_inv _ := funext (fun i => Empty.elim i) }
  let r : C.Reindex D := ⟨Equiv.equivOfIsEmpty ..,e,isEmptyElim,isEmptyElim⟩
  refine Same.of_eq r (fun i => isEmptyElim (α := C.I) i) ?_
  exact Fintype.sum_empty _

private theorem pi_pile_aux (n : ℕ) (h : Fintype.card ι ≤ n) (A : ι → Block α P) :
    (pi A).pile = ∑ i, (A i).pile := by
  classical
  induction n generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rw [Fintype.sum_empty]
    exact pile_eq.mpr (pi_empty A)
  | succ n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [Fintype.sum_empty]
      exact pile_eq.mpr (pi_empty A)
    | inr hne =>
      let j := hne.some
      have lt := Fintype.card_subtype_lt (p := fun i => i ≠ j) (x := j) (by simp)

      rw [pile_eq.mpr (split A j),prod_pile,Fintype.sum_eq_add_sum_subtype_ne _ j,
        ih (Nat.le_of_lt_succ (lt.trans_le h))]

/-- Indexed juxtaposition computes monoid sum. -/
@[simp] theorem pi_pile (A : ι → Block α P) : (pi A).pile = ∑ i, (A i).pile :=
  pi_pile_aux _ le_rfl A

theorem Same.pi {A B : ι → Block α P} (h : ∀ i, Same (A i) (B i)) :
    Same (Block.pi A) (Block.pi B) := by
  rw [← pile_eq,pi_pile,pi_pile]
  exact Finset.sum_congr rfl (fun i _ => pile_eq.mpr (h i))

end Block
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Functor -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

namespace Pile

/-- Forget starts/tests. -/
def bag : Pile α P →+ Multiset W where
  toFun := Quotient.lift (fun A => A.slots.bag) (fun _ _ h => Block.Same.bag h)
  map_zero' := SlotList.bag_nil
  map_add' x y := by
    rw [← pile_out x, ← pile_out y]
    exact SlotList.bag_prod x.out.slots y.out.slots

@[simp] theorem bag_pile (A : Block α P) : bag A.pile = A.slots.bag := rfl

@[simp] theorem bag_out (x : Pile α P) : x.out.slots.bag = bag x := by
  rw [← bag_pile,pile_out]

end Pile

namespace Block

variable (ρ : Rename α β)

theorem map_prod (A B : Block α P) :
    Same ((A.prod B).map ρ) ((A.map ρ).prod (B.map ρ)) :=
  Same.of_eq
    ⟨Equiv.refl (A.c.I ⊕ B.c.I), Equiv.refl (A.c.Ω × B.c.Ω),
     by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩
    (fun _ => rfl) (Test.pull_id _).symm

theorem map_nil : Same ((nil : Block α P).map ρ) nil :=
  Same.of_eq
    ⟨Equiv.refl Empty,
      ⟨fun _ i => Empty.elim i, fun _ i => Empty.elim i,
       fun _ => funext fun i => Empty.elim i, fun _ => funext fun i => Empty.elim i⟩,
      fun i => Empty.elim i, fun i => Empty.elim i⟩
    (fun i => Empty.elim i) rfl

end Block

namespace Pile

/-- Renaming acts additively on piles. -/
def map (ρ : Rename α β) : Pile α P →+ Pile β P where
  toFun := Quotient.lift (fun A => (A.map ρ).pile)
    (fun _ _ h => Block.pile_eq.mpr (Block.Same.map h ρ))
  map_zero' := Block.pile_eq.mpr (Block.map_nil ρ)
  map_add' x y := by
    rw [← pile_out x, ← pile_out y]
    exact Block.pile_eq.mpr (Block.map_prod ρ x.out y.out)

@[simp] theorem bag_map (ρ : Rename α β) (x : Pile α P) :
    bag (map ρ x) = (bag x).map ρ.slot :=
  by
    rw [← pile_out x]
    exact x.out.slots.bag_map ρ.slot

end Pile

namespace Block

@[simp] theorem map_pile (ρ : Rename α β) (A : Block α P) :
    (A.map ρ).pile = Pile.map ρ A.pile := rfl

theorem map_pi (ρ : Rename α β) [Fintype ι] (A : ι → Block α P) :
    Same ((pi A).map ρ) (pi (fun i => (A i).map ρ)) := by
  rw [← pile_eq]
  simp

end Block

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Tape -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

/-- Block on a fixed context. -/
structure Tape (c : Ctx α) (P : Ports) where
  s : c.I → ℝ
  t : Test P c.Ω

variable {c d : Ctx α}

namespace Tape

def block (x : Tape c P) : Block α P := ⟨c,x.s,x.t⟩

/-- Total reads requested (includes starts). -/
def scene (x : Tape c P) : Test P c.Ω := c.reveals x.s + x.t

theorem slots_block (x : Tape c P) :
    x.block.slots = c.toSlotList := rfl

def prod (x : Tape c P) (y : Tape d P) : Tape (c.prod d) P :=
  ⟨Sum.elim x.s y.s,x.t.pull Prod.fst + y.t.pull Prod.snd⟩

theorem prod_block (x : Tape c P) (y : Tape d P) :
    (x.prod y).block = x.block.prod y.block := rfl

variable (c)

/-- Only starts. -/
def blank (s : c.I → ℝ) : Tape c P := ⟨s,0⟩

/-- Constant starts. Depth zero gives the zero tape. -/
def step (a : ℝ) : Tape c P := blank c fun _ => a

instance : Zero (Tape c P) := ⟨step c 0⟩

theorem zero_block : (0 : Tape c P).block = .noop c := rfl

/-- Zero starts. -/
def play (t : Test P c.Ω) : Tape c P := ⟨0,t⟩

/-- One exact read, with zero starts. -/
def tap (a : ℝ) {X : Type} (f : c.Ω → X) : Tape c P := play c (Test.exact a f)

end Tape

def Block.tape (A : Block α P) : Tape A.c P := ⟨A.s,A.t⟩

variable {K : Clock}

namespace Db

/-- Tape price. -/
def fare (p : Db α K) (v) (x : Tape c (K.ports v)) : ℝ := p.cost v x.block

variable {p : Db α K}

theorem Invariant.fare_mono (h : p.Invariant) {v} {x y : Tape c (K.ports v)}
    (l : x.scene ≤ y.scene) : p.fare v x ≤ p.fare v y :=
  h.mono _ _ l

/-- Stitching bound. Add depths for matched reads (second side exact; tape cold). -/
theorem LocalCore.merge (h : p.LocalCore c) {v} {x z : Tape c (K.ports v)}
    {y : Tape c Clock.dry} (l : x.scene.Stitch y.scene z.scene) :
    p.fare v z ≤ p.fare v x + p.fare none y :=
  h.stitch l

theorem LocalCore.fare_zero (h : p.LocalCore c) (v) :
    p.fare v (0 : Tape c _) = 0 :=
  h.zero v

theorem LocalCore.fare_step (h : p.LocalCore c) (a b : ℝ) (ha : 0 ≤ a) :
    p.fare none (.step c (a*b)) = a * p.fare none (.step c b) :=
  h.scale a ha (fun _ => b) 0

theorem LocalCore.fare_tap (h : p.LocalCore c) (a : ℝ) (ha : 0 ≤ a)
    {X : Type} (f : c.Ω → X) :
    p.fare none (.tap c a f) = a * p.ent c f := by
  have h := h.scale a ha 0 (.exact 1 f)
  rw [smul_zero, Test.exact_retime, mul_one] at h
  exact h

end Db

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Scene -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P Q : Ports} {c d : Ctx α}

namespace Ctx

theorem reveals_prod (c d : Ctx α) (s : c.I → ℝ) (t : d.I → ℝ) :
    (c.prod d).reveals (P := P) (Sum.elim s t) =
    (c.reveals s).pull Prod.fst + (d.reveals t).pull Prod.snd := by
  unfold reveals
  rw [Test.sum_pull,Test.sum_pull]
  exact Fintype.sum_sum_type _

theorem reveals_mono {s t : c.I → ℝ} (l : ∀ i, s i ≤ t i) :
    c.reveals (P := P) s ≤ c.reveals t :=
  Test.sum_le.mpr fun i _ =>
    (Test.exact_mono (l i)).trans (Test.le_total (fun j => Test.exact (t j) (c.sym j)) i)

theorem exact_rev (c : Ctx α) (a : ℝ) :
    Test.exact a id ≤ c.reveals (P := P) (fun _ => a) := by
  refine Test.exact_le.mpr fun x y h => ?_
  apply c.symbols.injective
  funext i
  exact h.eq (Test.le_total (fun j => Test.exact a (c.sym j)) i)

theorem rev_exact (c : Ctx α) (a : ℝ) :
    c.reveals (P := P) (fun _ => a) ≤ Test.exact a id :=
  Test.sum_le.mpr fun i _ => Test.exact_le.mpr fun _ _ h =>
    congrArg (c.sym i) (h.eq (f := id) le_rfl)

end Ctx
namespace Tape

theorem prod_scene (x : Tape c P) (y : Tape d P) :
    (x.prod y).scene = x.scene.pull Prod.fst + y.scene.pull Prod.snd := by
  change (c.prod d).reveals (Sum.elim x.s y.s) +
    (x.t.pull Prod.fst + y.t.pull Prod.snd) = (c.reveals x.s + x.t).pull Prod.fst +
      (d.reveals y.s + y.t).pull Prod.snd
  rw [Ctx.reveals_prod, Test.add_pull, Test.add_pull]
  exact add_add_add_comm ..

theorem prod_mono {x x' : Tape c P} {y y' : Tape d P}
    (h : x.scene ≤ x'.scene) (k : y.scene ≤ y'.scene) :
    (x.prod y).scene ≤ (x'.prod y').scene := by
  rw [prod_scene,prod_scene,Test.add_le]
  exact ⟨(Test.pull_mono h _).trans Test.fst_le,
    (Test.pull_mono k _).trans Test.snd_le⟩

theorem prod_stitch {x z : Tape c P} {y : Tape c Q}
    {x' z' : Tape d P} {y' : Tape d Q}
    (h : x.scene.Stitch y.scene z.scene)
    (k : x'.scene.Stitch y'.scene z'.scene) :
    (x.prod x').scene.Stitch (y.prod y').scene (z.prod z').scene := by
  rw [prod_scene,prod_scene,prod_scene]
  exact ((h.pull Prod.fst).up Test.fst_le Test.fst_le).add
    ((k.pull Prod.snd).up Test.snd_le Test.snd_le)

theorem blank_scene (c : Ctx α) (s : c.I → ℝ) :
    (blank c s : Tape c P).scene = c.reveals s := add_zero _

variable (c)

theorem step_scene (a : ℝ) :
    (step c a : Tape c P).scene = c.reveals (fun _ => a) :=
  blank_scene ..

variable {X : Type}

theorem step_read (a : ℝ) (f : c.Ω → X) :
    Test.exact a f ≤ (step c a : Tape c P).scene := by
  rw [step_scene]
  exact Test.exact_le.mpr fun _ _ h => congrArg f (h.eq (c.exact_rev a))

theorem step_le (a : ℝ) :
    (step c a : Tape c P).scene ≤ Test.exact a id := by
  rw [step_scene]
  exact c.rev_exact a

theorem zero_read (f : c.Ω → X) :
    Test.exact 0 f ≤ (0 : Tape c P).scene :=
  step_read ..

theorem tap_read (a : ℝ) (f : c.Ω → X) :
    Test.exact a f ≤ (tap c a f : Tape c P).scene :=
  Test.snd_le

theorem tap_scene (a : ℝ) (f : c.Ω → X) :
    (tap c a f : Tape c P).scene = (0 : Tape c P).scene + Test.exact a f :=
  congrArg (· + _) (step_scene c 0).symm

theorem zero_le_tap (a : ℝ) (f : c.Ω → X) :
    (0 : Tape c P).scene ≤ (tap c a f : Tape c P).scene := by
  rw [tap_scene]; exact Test.fst_le

theorem step_stitch (a b e : ℝ) (he : e ≤ a+b) :
    (step c a : Tape c P).scene.Stitch (step c b : Tape c Q).scene
      (step c e : Tape c P).scene :=
  (Test.Stitch.tap a b (step_read c a id) (step_read c b id) he).down (step_le c e)

variable {c}

theorem stitch_zero (x : Tape c P) :
    x.scene.Stitch (0 : Tape c Q).scene x.scene :=
  Test.Stitch.left le_rfl fun _ _ => zero_read ..

-- Cold probes impossible; stitch arbitrary on right

theorem zero_stitch (y : Tape c Clock.dry) :
    (0 : Tape c Clock.dry).scene.Stitch y.scene y.scene := by
  refine Test.Stitch.of_mem ?_
  rintro ⟨a, X|p, f⟩ h
  · exact Test.Stitch.tap 0 a (zero_read c _) (Test.singleton_le.mpr (Test.can_of_mem h))
      (by rw [zero_add])
  · exact PEmpty.elim p

theorem tap_stitch (a : ℝ) (f : c.Ω → X) :
    (0 : Tape c P).scene.Stitch (tap c a f : Tape c Q).scene
      (tap c a f : Tape c P).scene := by
  have h := (stitch_zero (0 : Tape c P)).up (Q := Q) le_rfl (zero_le_tap c a f)
  exact (h.add (Test.Stitch.tap 0 a (zero_read c f) (tap_read c a f)
    (zero_add a).symm.le)).down (tap_scene ..).le

theorem clamp_lower {x : Tape c P} {a : ℝ} (hx : x.block.Clamp a) :
    (step c (-a) : Tape c P).scene ≤ x.scene := by
  rw [step_scene]
  exact (Ctx.reveals_mono (fun i => (abs_le.mp (hx.1 i)).1)).trans Test.fst_le

theorem clamp_upper {x : Tape c P} {a : ℝ} (hx : x.block.Clamp a) :
    x.scene ≤ (step c a : Tape c P).scene := by
  refine Test.add_le.mpr ⟨?_, ?_⟩
  · rw [step_scene]; exact Ctx.reveals_mono fun i => (abs_le.mp (hx.1 i)).2
  · rw [← Test.pull_id x.t]
    exact Test.Bounded.pull_le hx.2 (Test.exact_le.mp (step_read c a id))

end Tape
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Tap -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports} {c d : Ctx α} {X Y : Type}

/-- Block with one exact read and zero starts. -/
abbrev Ctx.tap (c : Ctx α) (a : ℝ) (f : c.Ω → X) : Block α P :=
  (Tape.tap c a f).block

theorem Ctx.slots_tap (a : ℝ) (f : c.Ω → X) :
    (c.tap (P := P) a f).slots = c.toSlotList := rfl

namespace Block.Same

/-- Equivalent taps via matching fibers. -/
theorem tap (r : c.Reindex d) (a : ℝ) (f : c.Ω → X) (g : d.Ω → Y)
    (h : ∀ u v, f u = f v ↔ g (r.b u) = g (r.b v)) :
    (c.tap (P := P) a f).Same (d.tap a g) :=
  ⟨r,fun _ => rfl,
    show AntisymmRel (· ≤ ·) (Test.exact (P := P) a f) (Test.exact a (g ∘ r.b)) from
    ⟨Test.exact_le.mpr fun u v h' => (h u v).mpr (h'.eq (f := g ∘ r.b) le_rfl),
     Test.exact_le.mpr fun u v h' => (h u v).mp (h'.eq (f := f) le_rfl)⟩⟩

theorem tap_fst (a : ℝ) (f : c.Ω → X) (d : Ctx α) :
    ((c.prod d).tap (P := P) a (f ∘ Prod.fst)).Same
      ((c.tap a f).prod (.noop d)) := by
  refine of_eq (.refl (c.prod d)) (by rintro (_|_) <;> rfl) ?_

  change Test.exact (P := P) a (f ∘ (Prod.fst : c.Ω × d.Ω → _)) =
    (Test.exact a (f ∘ Prod.fst) + 0).pull id
  rw [add_zero,Test.pull_id]

theorem tap_snd (c : Ctx α) (a : ℝ) (g : d.Ω → Y) :
    ((c.prod d).tap (P := P) a (g ∘ Prod.snd)).Same
      ((noop c).prod (d.tap a g)) := by
  refine of_eq (.refl (c.prod d)) (by rintro (_|_) <;> rfl) ?_
  change Test.exact (P := P) a (g ∘ (Prod.snd : c.Ω × d.Ω → _)) =
    (0 + Test.exact a (g ∘ Prod.snd)).pull id
  rw [zero_add,Test.pull_id]

theorem tap_noop (a : ℝ) (f : c.Ω → X) (h : ∀ u v, f u = f v) :
    (c.tap (P := P) a f).Same (.noop c) :=
  ⟨.refl c,fun _ => rfl,Test.exact_le.mpr fun _ _ _ => h _ _,Test.nonneg⟩

theorem tap_prod (a : ℝ) (f : c.Ω → X) (g : d.Ω → Y) :
    ((c.prod d).tap (P := P) a (fun v => (f v.1,g v.2))).Same
      ((c.tap a f).prod (d.tap a g)) := by
  refine ⟨.refl (c.prod d),by rintro (_|_) <;> rfl,?_⟩
  let z (v : c.Ω × d.Ω) := (f v.1,g v.2)
  change AntisymmRel (· ≤ ·) (Test.exact (P := P) a z)
    ((Test.exact a (f ∘ Prod.fst) + Test.exact a (g ∘ Prod.snd)).pull id)

  rw [Test.pull_id]
  constructor
  · exact Test.exact_le.mpr fun _ _ h => Prod.ext
      (h.eq (f := f ∘ Prod.fst) Test.fst_le) (h.eq (f := g ∘ Prod.snd) Test.snd_le)
  · exact Test.add_le.mpr
      ⟨Test.exact_le.mpr fun _ _ h => congrArg Prod.fst (h.eq (f := z) le_rfl),
       Test.exact_le.mpr fun _ _ h => congrArg Prod.snd (h.eq (f := z) le_rfl)⟩

theorem tap_pi [Fintype ι] (a : ℝ) (c : ι → Ctx α)
    {X : ι → Type} (f : ∀ i, (c i).Ω → X i) :
    ((Ctx.pi c).tap (P := P) a (fun v i => f i (v i))).Same
      (.pi (fun i => (c i).tap a (f i))) := by
  refine ⟨.refl (Ctx.pi c),fun _ => rfl,?_⟩
  let z (v : (Ctx.pi c).Ω) (i : ι) := f i (v i)
  let t (i) : Test P (Ctx.pi c).Ω := Test.exact a fun v => z v i
  change AntisymmRel (· ≤ ·) (Test.exact a z) ((∑ i, t i).pull id)
  rw [Test.pull_id]
  exact ⟨Test.exact_le.mpr fun _ _ h => funext fun i => h.eq (f := fun v => z v i)
      (Test.le_total t i),
    Test.sum_le.mpr fun i _ => Test.exact_le.mpr fun _ _ h =>
      congrFun (h.eq (f := z) le_rfl) i⟩

end Block.Same

namespace Ctx.Reindex

variable (c d) (e : Ctx α)

def swap : (c.prod d).Reindex (d.prod c) :=
  ⟨Equiv.sumComm c.I d.I,Equiv.prodComm c.Ω d.Ω,
   by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩

def assoc : ((c.prod d).prod e).Reindex (c.prod (d.prod e)) :=
  ⟨Equiv.sumAssoc c.I d.I e.I,Equiv.prodAssoc c.Ω d.Ω e.Ω,
   by rintro ((_|_)|_) <;> rfl, by rintro ((_|_)|_) x <;> rfl⟩

end Ctx.Reindex

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Mix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {g : Grid} {α β K I : Shape g} {C : Catalog g} {P : Ports}

namespace Bundle

variable (x y : Bundle C α) (b : Bundle C (K.prod I)) (k : Bundle C K) (i : Bundle C I)

/-- Unpack product-bundle label into individual labels. -/
def prodView (x : Bundle C α) (z : Bundle C β) :
    (x.prod z).ctx.Reindex (x.ctx.prod z.ctx) where
  a := Equiv.refl (x.l.I ⊕ z.l.I)
  b := {
    toFun u := (fun r => (u r).1,fun r => (u r).2)
    invFun u r := (u.1 r,u.2 r)
    left_inv _ := rfl
    right_inv _ := rfl }
  ha := by rintro (_|_) <;> rfl
  hb := by rintro (_|_) u <;> rfl

def piView {ι : Type} [Fintype ι] {X : ι → Shape g} (u : ∀ j, Bundle C (X j)) :
    (pi u).ctx.Reindex (.pi fun j => (u j).ctx) where
  a := Equiv.refl (Σ j, (u j).l.I)
  b := {
    toFun v j r := v r j
    invFun w r j := w j r
    left_inv _ := rfl, right_inv _ := rfl }
  ha _ := rfl
  hb _ _ := rfl

def turnView (x : Bundle C α) (e : α.Iso β) :
    (x.turn e).ctx.Reindex x.ctx where
  a := Equiv.refl x.l.I
  b := Equiv.arrowCongr (.refl _) e.symm.toEquiv
  ha _ := rfl
  hb _ _ := rfl

/-- Block for `Db.diff`. -/
abbrev diff (x y : Bundle C α) : Block C.Sym P :=
  (x.prod y).read 1 (fun u r => (u r).1 - (u r).2)

/-- Block for `Db.minusK`. -/
abbrev minusK (b : Bundle C (K.prod I)) (k : Bundle C K) : Block C.Sym P :=
  (b.prod k).read 1 (fun u r => (u r).1 - ((u r).2,0))

/-- Block for `Db.minusI`. -/
abbrev minusI (i : Bundle C I) (b : Bundle C (K.prod I)) : Block C.Sym P :=
  (i.prod b).read 1 (fun u r => (u r).1 - (u r).2.2)

theorem slots_diff :
    (diff (P := P) x y).slots = x.slots.prod y.slots := slots_prod ..
theorem slots_minusK :
    (minusK (P := P) b k).slots = b.slots.prod k.slots := slots_prod ..
theorem slots_minusI :
    (minusI (P := P) i b).slots = i.slots.prod b.slots := slots_prod ..

def Delta (α : Shape g) (v : α.Label × α.Label) : α.Label :=
  v.1 - v.2

theorem diff_tap :
    (diff (P := P) x y).Same ((x.ctx.prod y.ctx).tap 1 (Delta α)) :=
  Block.Same.tap (prodView x y) 1 (fun u r => (u r).1 - (u r).2)
    (Delta α) (fun _ _ => Iff.rfl)

theorem diff_comm : (diff (P := P) x y).Same (diff y x) := by
  refine (diff_tap x y).trans (Block.Same.trans
    (Block.Same.tap (.swap x.ctx y.ctx) 1 (Delta α) (Delta α) ?_) (diff_tap y x).symm)

  change ∀ u v : α.Label × α.Label,
    u.1 - u.2 = v.1 - v.2 ↔ u.2 - u.1 = v.2 - v.1
  intro u v
  rw [← neg_sub u.1 u.2, ← neg_sub v.1 v.2, neg_inj]

end Bundle

theorem Db.Invariant.diff_comm {S : Clock} {p : Db C.Sym S}
    (h : p.Invariant) (x y : Bundle C α) :
    p.diff x y = p.diff y x :=
  Block.Same.cost (v := none) (Bundle.diff_comm x y) h

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Wiring -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace Bundle

variable {g : Grid} {C : Catalog g} {α β : Shape g} {P : Ports}

/-- Same keys up to order: get context reindexing acting by wiring labels. -/
theorem rewire (a : Bundle C α) (b : Bundle C β) (bag : a.l.bag = b.l.bag) :
    ∃ e : α.Iso β, ∃ r : a.ctx.Reindex b.ctx,
      ∀ (v : α.Label) j, r.b v j = e (v j) := by
  obtain ⟨s,h⟩ := (a.l.bag_eq_iff _).mp bag
  clear bag
  obtain ⟨@⟨I,inst,f⟩,x⟩ := a
  change I ≃ b.l.I at s
  have h : f = fun i => b.l.slot (s i) := funext h
  subst f
  let p := LinearEquiv.piCongrLeft g.𝕜 (fun i => (C.shape (b.l.slot i)).Sig) s
  let e : α.Iso β := (x.trans p).trans b.coords.symm
  have sub (v : α.Sig) : p.symm (b.coords (e v)) = x v := by
    change p.symm (b.coords (b.coords.symm (p (x v)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  refine ⟨e,⟨s,Equiv.arrowCongr (.refl _) e.toEquiv,fun _ => rfl,?_⟩,fun _ _ => rfl⟩
  intro i v
  change (fun j => x (v j) i) = (fun j => b.coords (e (v j)) (s i))
  exact funext fun j => congrFun (sub (v j)).symm i

/-- Redraw the difference test on any presentation of the reference bundle. -/
theorem relocate (a b : Bundle C α) (y : Bundle C β) (bag : b.l.bag = y.l.bag) :
    ∃ x : Bundle C β, x.l = a.l ∧ (diff (P := P) x y).Same (diff a b) := by
  obtain ⟨e,r,h⟩ := rewire y b bag.symm
  refine ⟨a.turn e.symm, rfl, (diff_tap ..).trans (Block.Same.trans
    (Block.Same.tap ((a.turnView e.symm).prod r) 1 (Delta β) (Delta α) ?_)
    (diff_tap ..).symm)⟩
  intro v w
  change β.Label × β.Label at v w
  change v.1 - v.2 = w.1 - w.2 ↔
    (fun j => e (v.1 j) - r.b v.2 j) = (fun j => e (w.1 j) - r.b w.2 j)
  simp only [funext_iff,Pi.sub_apply,h,← map_sub,e.injective.eq_iff]

end Bundle
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Clamp -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Block
variable {P : Ports} {A B : Block α P} {d : ℝ}

theorem Clamp.bounded (h : A.Clamp d) : A.t.Bounded d := h.2

theorem clamp_nil : (nil : Block α P).Clamp d :=
  ⟨fun i => Empty.elim i, Test.bounded_zero⟩

theorem Clamp.prod (h : A.Clamp d) (k : B.Clamp d) : (A.prod B).Clamp d :=
  ⟨by rintro (i|i); exact h.1 i; exact k.1 i,
    Test.bounded_add.mpr ⟨Test.bounded_pull.mpr h.bounded,Test.bounded_pull.mpr k.bounded⟩⟩

theorem clamp_pi [Fintype ι] {X : ι → Block α P} (h : ∀ i, (X i).Clamp d) :
    (pi X).Clamp d :=
  ⟨fun i => (h i.1).1 _, Test.bounded_sum.mpr fun i _ => Test.bounded_pull.mpr (h i).bounded⟩

end Block

theorem Ctx.clamp_tap {P : Ports} (c : Ctx α) {V : Type} (a : ℝ) (f : c.Ω → V) {d}
    (hd : 0 ≤ d) (ha : a ≤ d) : (c.tap (P := P) a f).Clamp d :=
  ⟨fun _ => (abs_zero.trans_le hd), Test.bounded_exact.mpr ha⟩

namespace Bundle
variable {g : Grid} {C : Catalog g} {P : Ports} {X K I : Shape g} {d : ℝ}

theorem clamp_proj (x : Bundle C (K.prod I)) (s a : ℝ)
    (hs : |s| ≤ d) (ha : a ≤ d) :
    (x.proj (P := P) s a).Clamp d :=
  ⟨fun _ => hs, Test.bounded_exact.mpr ha⟩

theorem clamp_read (x : Bundle C X) (a : ℝ) {V : Type} (f : X.Label → V)
    (hd : 0 ≤ d) (ha : a ≤ d) : (x.read (P := P) a f).Clamp d :=
  Ctx.clamp_tap _ _ _ hd ha

theorem clamp_diff (x y : Bundle C X) (hd : 1 ≤ d) :
    (x.diff (P := P) y).Clamp d :=
  clamp_read _ _ _ (zero_le_one.trans hd) hd

end Bundle

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Empty -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace Bundle

variable {g : Grid} {C : Catalog g} {α : Shape g} {P : Ports}

/-- Adjoin an empty image. -/
abbrev stub (a : Bundle C α) : Bundle C (α.prod (.empty g)) :=
  a.turn {
    toFun x := (x,0)
    invFun x := x.1
    left_inv _ := rfl
    right_inv _ := Prod.ext rfl (funext fun i => Empty.elim i)
    map_add' _ _ := Prod.ext rfl (zero_add _).symm
    map_smul' _ _ := Prod.ext rfl (smul_zero _).symm }

theorem l_stub (a : Bundle C α) : a.stub.l = a.l := rfl

theorem proj_empty (b : Bundle C (α.prod (.empty g))) (d : ℝ) :
    (b.proj (P := P) 0 d).Same (.noop b.ctx) :=
  Block.Same.tap_noop (c := b.ctx) d (fun v t => (v t).2) (fun _ _ => funext fun _ => funext fun i => Empty.elim i)

theorem minusK_stub (a b : Bundle C α) :
    (a.stub.minusK (P := P) b).Same (a.diff b) := by
  let r : (a.stub.prod b).ctx.Reindex (a.prod b).ctx :=
    .trans (prodView ..) (.trans (.prod (turnView ..) (.refl _)) (prodView ..).symm)
  refine Block.Same.tap r 1 (fun v t => (v t).1 - ((v t).2,0))
    (fun v t => (v t).1 - (v t).2) ?_
  intro v w
  exact ⟨fun h => funext fun t => congrArg Prod.fst (congrFun h t),
    fun h => funext fun t => Prod.ext (congrFun h t) (funext fun i => Empty.elim i)⟩

end Bundle
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Sums -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {ι : Type*} [Fintype ι] {f g : ι → ℝ} {r : ℝ}

theorem sum_bound (h : ∀ i, f i ≤ r) :
    ∑ i, f i ≤ Fintype.card ι * r :=
  (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans_eq (by simp)

theorem abs_sum_bound (h : ∀ i, |f i| ≤ r) :
    |∑ i, f i| ≤ Fintype.card ι * r :=
  (Finset.abs_sum_le_sum_abs ..).trans (sum_bound h)

theorem sum_err (h : ∀ i, |f i - g i| ≤ r) :
    |∑ i, f i - ∑ i, g i| ≤ Fintype.card ι * r := by
  rw [← Finset.sum_sub_distrib]; exact abs_sum_bound h

theorem sum_add_err (h : ∀ i, f i ≤ g i + r) :
    ∑ i, f i ≤ ∑ i, g i + Fintype.card ι * r :=
  (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [Finset.sum_add_distrib])

variable {T : Type*} {l : SlotList T}

theorem abs_total_bound {f : T → ℝ} (h : l.All fun i => |f i| ≤ r) :
    |l.total f| ≤ l.size * r :=
  abs_sum_bound h

theorem total_err {f g : T → ℝ} (h : l.All fun i => |f i - g i| ≤ r) :
    |l.total f - l.total g| ≤ l.size * r :=
  sum_err h

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Distribute -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Ctx.Reindex

variable [Fintype ι]

def distribute (c d : ι → Ctx α) :
    ((Ctx.pi c).prod (Ctx.pi d)).Reindex (.pi fun i => (c i).prod (d i)) where
  a := {
    toFun
      | .inl ⟨i,j⟩ => ⟨i,.inl j⟩
      | .inr ⟨i,j⟩ => ⟨i,.inr j⟩
    invFun
      | ⟨i,.inl j⟩ => .inl ⟨i,j⟩
      | ⟨i,.inr j⟩ => .inr ⟨i,j⟩
    left_inv := by rintro (_|_) <;> rfl
    right_inv := by rintro ⟨_,(_|_)⟩ <;> rfl }
  b := {
    toFun x i := (x.1 i,x.2 i)
    invFun x := (fun i => (x i).1, fun i => (x i).2)
    left_inv _ := rfl, right_inv _ := rfl }
  ha := by rintro (_|_) <;> rfl
  hb := by rintro (_|_) x <;> rfl

def mapPi (ρ : Rename α β) (c : ι → Ctx α) :
    (ρ.ctx (.pi c)).Reindex (.pi fun i => ρ.ctx (c i)) where
  a := Equiv.refl (Σ i, (c i).I)
  b := Equiv.refl (∀ i, (c i).Ω)
  ha _ := rfl
  hb _ _ := rfl

end Ctx.Reindex

end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Fusion -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace Bundle

variable {g : Grid} {C : Catalog g} {α : Shape g} {P : Ports}

variable {ι : Type} [Fintype ι]
variable {X K I : ι → Shape g} (a a' : ∀ j, Bundle C (X j))
variable (b : ∀ j, Bundle C ((K j).prod (I j))) (k : ∀ j, Bundle C (K j))

theorem diff_pi :
    (diff (P := P) (.pi a) (.pi a')).Same (.pi fun j => diff (a j) (a' j)) := by
  let c j := ((a j).prod (a' j)).ctx
  let r : ((pi a).prod (.pi a')).ctx.Reindex (.pi c) :=
    .trans (prodView ..) (.trans (.prod (piView a) (piView a'))
      (.trans (.distribute ..) (.pi fun _ => (prodView ..).symm)))
  let f (j) (v : (c j).Ω) := fun t => (v t).1 - (v t).2
  refine (Block.Same.tap r 1 (fun v t => (v t).1 - (v t).2) (fun v j => f j (v j)) ?_).trans
    (Block.Same.tap_pi 1 c f)
  intro v w
  exact ⟨fun h => funext fun j => funext fun t => congrFun (congrFun h t) j,
    fun h => funext fun t => funext fun j => congrFun (congrFun h j) t⟩

/-- Reindex fused context to array of contexts. -/
def fuseView : (fuse b).ctx.Reindex (.pi fun j => (b j).ctx) :=
  (turnView ..).trans (piView b)

theorem proj_fuse (d : ℝ) :
    ((fuse b).proj (P := P) 0 d).Same (.pi fun j => (b j).proj 0 d) := by
  let c j := (b j).ctx
  let f (j) (v : (c j).Ω) := fun t => (v t).2
  refine (Block.Same.tap (fuseView b) d (fun v t => (v t).2) (fun v j => f j (v j)) ?_).trans
    (Block.Same.tap_pi d c f)
  intro v w
  exact ⟨fun h => funext fun j => funext fun t => congrFun (congrFun h t) j,
    fun h => funext fun t => funext fun j => congrFun (congrFun h j) t⟩

theorem minusK_fuse :
    ((fuse b).minusK (P := P) (.pi k)).Same (.pi fun j => (b j).minusK (k j)) := by
  let c j := ((b j).prod (k j)).ctx
  let r : ((fuse b).prod (.pi k)).ctx.Reindex (.pi c) :=
    .trans (prodView ..) (.trans (.prod (fuseView b) (piView k))
      (.trans (.distribute ..) (.pi fun _ => (prodView ..).symm)))
  let f (j) (v : (c j).Ω) := fun t => (v t).1 - ((v t).2,0)
  refine (Block.Same.tap r 1 (fun v t => (v t).1 - ((v t).2,0)) (fun v j => f j (v j)) ?_).trans
    (Block.Same.tap_pi 1 c f)
  intro v w
  constructor
  · intro h
    exact funext fun j => funext fun t => Prod.ext
      (congrFun (congrArg Prod.fst (congrFun h t)) j)
      (congrFun (congrArg Prod.snd (congrFun h t)) j)
  · intro h
    exact funext fun t => Prod.ext
      (funext fun j => congrArg Prod.fst (congrFun (congrFun h j) t))
      (funext fun j => congrArg Prod.snd (congrFun (congrFun h j) t))

end Bundle
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Execute_Deck -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace SlotList
variable {A B : Type*}

/-- Repeat l and append r. -/
abbrev deck (k : ℕ) (l : SlotList A) (r : SlotList B) : SlotList (A ⊕ B) :=
  (pi fun _ : Fin k => l.map Sum.inl).prod (r.map Sum.inr)

variable {V : Type*} [AddCommMonoid V] (k : ℕ) (l : SlotList A) (r : SlotList B)

theorem size_deck : (deck k l r).size = k * l.size + r.size := by
  simp [deck,size_prod,size_pi,size_map]

theorem total_deck (f : A ⊕ B → V) :
    (deck k l r).total f = k • l.total (fun a => f (.inl a)) + r.total (fun b => f (.inr b)) := by
  simp [deck,total_prod,total_pi,total_map]

theorem all_deck (p : A ⊕ B → Prop)
    (a : l.All fun a => p (.inl a)) (b : r.All fun b => p (.inr b)) :
    (deck k l r).All p := by
  simp only [deck,all_prod,all_pi,all_map]; exact ⟨fun _ => a,b⟩

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Pay -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
end

/- OAI_NumberTheory_EllipticRank_Inv_API_Good -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

private theorem lot_bounds (s : Scale) :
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

variable {f : P.C.Fork} {t : P.C.Tok}

theorem good_seed (x : P.C.Key) : P.Good (.seed x) :=
  ⟨P.vol_le _, Nat.zero_le _⟩

theorem good_child (b : Bool) : P.Good (f.child b) ↔ P.GoodFork f := .rfl

theorem Good.vol (h : P.Good t) : t.shape.vol ≤ P.s.M := h.1.vol

theorem GoodFork.child (h : P.GoodFork f) (b : Bool) : P.Good (f.child b) := h

theorem GoodFork.vol (h : P.GoodFork f) : f.shape.vol ≤ P.s.M := h.1.2.1

theorem GoodFork.n (h : P.GoodFork f) : f.n ≤ P.s.M := h.1.1

theorem GoodFork.arg (h : P.GoodFork f) (j) : P.Good (f.arg j) :=
  ⟨h.1.2.2 _,(f.arg_lt j).le.trans h.2⟩

theorem GoodFork.size (h : P.GoodFork f) : f.src.size ≤ P.s.M :=
  (show f.src.size = f.n from Fintype.card_fin _).le.trans h.n

theorem GoodFork.src (h : P.GoodFork f) : P.GoodLot f.src :=
  ⟨h.size,h.arg⟩

theorem good_nil (P : Palette) : P.GoodLot (.nil _) := by simp [GoodLot,SlotList.size_nil,SlotList.all_nil]

theorem GoodLot.vol {l : SlotList P.C.Tok} (h : P.GoodLot l) :
    l.total (fun t => t.shape.vol) ≤ (P.s.M : ℝ)^2 := by
  refine (SlotList.total_bound (l := l) (r := P.s.M) (fun i => (h.2 i).vol)).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) (Nat.cast_nonneg _)

namespace Trade

theorem in_good : ∀ t : P.Trade, P.GoodLot t.input
  | .reset _ _ h _ => h
  | .split _ h _ => h.src
  | .cash _ _ _ h => h

theorem out_good : ∀ t : P.Trade, P.GoodLot t.output
  | .reset _ _ _ h => h
  | .split _ h _ => by
    simp only [output,GoodLot,SlotList.all_prod,SlotList.all_single,SlotList.size_prod,SlotList.size_single]
    exact ⟨(lot_bounds P.s).1,h.child false,h.child true⟩
  | .cash .. => good_nil _

theorem vol_nn (t : P.Trade) : 0 ≤ t.vol :=
  SlotList.total_nn (fun _ => Shape.vol_nonneg _)

theorem vol_le (t : P.Trade) : t.vol ≤ (P.s.M : ℝ)^2 := t.in_good.vol

/-- Reset on empty bundle; useful to keep transaction family nonempty. -/
def idle (P : Palette) : P.Trade :=
  .reset (.nil _) (.nil _) (P.good_nil) (P.good_nil)

end Trade

namespace Joint

theorem size_slot (j : P.Joint) (i) : (j.list.slot i).slots.size ≤ P.s.M ^ 5 := by
  refine le_trans ?_ j.total
  rw [Block.slots_pi,SlotList.size_pi]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (j.list.slot i).slots.size) (Finset.mem_univ i)

end Joint

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Price_Rate -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {α β : Shape P.g} {ι : Type} [Fintype ι]

theorem werr_nn (s : P.W.Slot) : 0 ≤ werr s := by
  cases s with
  | key k => exact k.stamp.nn
  | aux _ => change 0 ≤ P.s.dust; exact inv_nonneg.mpr P.s.H_pos.le

theorem toll_nn (s : P.W.Slot) : 0 ≤ toll s := by
  cases s with
  | key k =>
    rw [toll]
    cases k.stamp.source
    · exact le_rfl
    · exact P.cost_nn _
  | aux _ => exact P.cost_nn _

theorem toll_le (s : P.W.Slot) : toll s ≤ (P.s.M : ℝ)^4 := by
  cases s with
  | key k =>
    rw [toll]
    cases k.stamp.source
    · change 0 ≤ (P.s.M : ℝ)^4; exact pow_nonneg (Nat.cast_nonneg _) _
    · exact P.cost_le _
  | aux _ => exact P.cost_le _

theorem Lot.bill_nn (x : P.Lot) : 0 ≤ x.bill :=
  SlotList.total_nn fun _ => toll_nn _

theorem Lot.bill_le (x : P.Lot) : x.bill ≤ x.size * (P.s.M : ℝ)^4 :=
  SlotList.total_bound fun _ => toll_le _

theorem we_nn (x : Bundle P.W α) : 0 ≤ we x :=
  SlotList.total_nn fun _ => werr_nn _

@[simp] theorem wr_turn (x : Bundle P.W α) (e : α.Iso β) :
    wr (x.turn e) = wr x := rfl

@[simp] theorem wr_single (k : P.Port) :
    wr (.single P.W k) = k.stamp.rate := by
  simp only [wr,Bundle.slots_eq,Bundle.l_single,SlotList.total_map,SlotList.total_single]; rfl

@[simp] theorem wr_one (s : P.Stamp) (α : Shape P.g) : wr (s.one α) = s.rate :=
  wr_single _

@[simp] theorem wr_prod (x : Bundle P.W α) (y : Bundle P.W β) :
    wr (x.prod y) = wr x + wr y := by
  simp only [wr,Bundle.slots_prod,SlotList.total_prod]

@[simp] theorem wr_pi {X : ι → Shape P.g} (x : ∀ i, Bundle P.W (X i)) :
    wr (.pi x) = ∑ i, wr (x i) := by
  simp only [wr,Bundle.slots_pi,SlotList.total_pi]

@[simp] theorem wr_nil (P : Palette) : wr (.nil P.W) = 0 := by
  simp only [wr,Bundle.slots_eq,Bundle.l_nil,SlotList.total_map,SlotList.total_nil]

@[simp] theorem we_turn (x : Bundle P.W α) (e : α.Iso β) :
    we (x.turn e) = we x := rfl

@[simp] theorem we_single (k : P.Port) :
    we (.single P.W k) = k.stamp.err := by
  simp only [we,Bundle.slots_eq,Bundle.l_single,SlotList.total_map,SlotList.total_single]; rfl

@[simp] theorem we_one (s : P.Stamp) (α : Shape P.g) : we (s.one α) = s.err :=
  we_single _

@[simp] theorem we_prod (x : Bundle P.W α) (y : Bundle P.W β) :
    we (x.prod y) = we x + we y := by
  simp only [we,Bundle.slots_prod,SlotList.total_prod]

@[simp] theorem we_pi {X : ι → Shape P.g} (x : ∀ i, Bundle P.W (X i)) :
    we (.pi x) = ∑ i, we (x i) := by
  simp only [we,Bundle.slots_pi,SlotList.total_pi]

@[simp] theorem we_nil (P : Palette) : we (.nil P.W) = 0 := by
  simp only [we,Bundle.slots_eq,Bundle.l_nil,SlotList.total_map,SlotList.total_nil]

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Lock_Plenty -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

/-- Plenty of one port: ordinary and abundant or fresh. -/
structure Plenty (w : P.Wallet) (s : ℝ) (k : P.Port) : Prop where
  hero : k.stamp.hero = false
  le (non : ¬ k.Native) : s ≤ w.shelf k

/-- Every port plentiful (auxiliaries allowed). Availability when size within threshold. -/
def Rich (w : P.Wallet) (s : ℝ) (l : P.Lot) : Prop :=
  l.All (Catalog.Slot.All (w.Plenty s))

variable {s t : ℝ} {k : P.Port} {l m : P.Lot}

theorem plenty_native (w : P.Wallet) (s) (h : k.Native) : w.Plenty s k :=
  ⟨h.hero, fun n => (n h).elim⟩

theorem Plenty.mono (h : w.Plenty s k) (e : t ≤ s) : w.Plenty t k :=
  ⟨h.hero, fun n => e.trans (h.le n)⟩

theorem Rich.map {w' : P.Wallet} (h : w.Rich s l)
    (e : ∀ k, w.Plenty s k → w'.Plenty t k) : w'.Rich t l := by
  refine SlotList.All.imp h ?_
  rintro (k | _)
  · exact e _
  · exact id

theorem Rich.mono (h : w.Rich s l) (e : t ≤ s) : w.Rich t l :=
  h.map fun _ p => p.mono e

theorem Rich.sub (h : w.Rich s l) (e : m.bag ≤ l.bag) : w.Rich s m :=
  SlotList.All.sub h e

theorem Rich.key (h : w.Rich s l) (g : 0 < needs l k) : w.Plenty s k :=
  needs_all h g

theorem Rich.hero (h : w.Rich s l) :
    l.All (Catalog.Slot.All (fun k => k.stamp.hero = false)) := by
  refine SlotList.All.imp h ?_
  rintro (_ | _)
  · exact Plenty.hero
  · exact id

theorem Rich.has (h : w.Rich s l) (e : (l.size : ℝ) ≤ s) : w.Has l := by
  intro k nk
  by_cases g : 0 < needs l k
  · exact (needs_le_size ..).trans (Nat.cast_le.mp (e.trans ((h.key g).le nk)))
  · omega

theorem Plenty.rich (h : w.Plenty s k) : w.Rich s (.single (.key k)) :=
  fun _ => h

theorem Plenty.has (h : w.Plenty s k) (e : 1 ≤ s) : w.Has (.single (.key k)) :=
  h.rich.has (by rwa [SlotList.size_single,Nat.cast_one])

theorem rich_nil (w : P.Wallet) (s) : w.Rich s (.nil _) := SlotList.all_nil

theorem Rich.prod (h : w.Rich s l) (g : w.Rich s m) : w.Rich s (l.prod m) :=
  (SlotList.all_prod ..).mpr ⟨h,g⟩

theorem rich_pi {ι : Type} [Fintype ι] {x : ι → P.Lot} (h : ∀ i, w.Rich s (x i)) :
    w.Rich s (.pi x) :=
  (SlotList.all_pi ..).mpr h

theorem rich_supply (w : P.Wallet) (s) (l : SlotList P.C.Slot) :
    w.Rich s (l.map P.supply.slot) := by
  refine SlotList.All.imp (supply_native l) ?_
  rintro (_ | _)
  · exact plenty_native w s
  · exact id

/-- Uses only heroes, original ports and auxiliaries. Compatible with lots without heroes. -/
def Special (l : P.Lot) : Prop :=
  l.All (Catalog.Slot.All (fun k => k.Native ∨ k.stamp.hero = true))

theorem Special.prod (h : Special l) (g : Special m) : Special (l.prod m) :=
  (SlotList.all_prod ..).mpr ⟨h,g⟩

theorem Special.unused (h : Special l) (nk : ¬ k.Native) (r : k.stamp.hero = false) :
    needs l k = 0 := by
  by_contra e
  rcases needs_all h (Nat.pos_of_ne_zero e) with hd|hd
  · exact nk hd
  · cases r.symm.trans hd

theorem Has.combine_special (h : w.Has l) (sp : Special l)
    (r : m.All (Catalog.Slot.All (fun k => k.stamp.hero = false)))
    (g : w.Has m) : w.Has (l.prod m) :=
  h.combine g (fun _ nk a b => a.ne' (sp.unused nk (needs_all r b)))

theorem Rich.combine (h : w.Rich s l) (g : w.Has m) (sp : Special m) (e : (l.size : ℝ) ≤ s) :
    w.Has (m.prod l) :=
  g.combine_special sp h.hero (h.has e)

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Lock_Geometry -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

structure Preserves (w : P.Wallet) (s : ℝ) (w' : P.Wallet) (t : ℝ) : Prop where
  le : t ≤ s
  plenty {k} : w.Plenty s k → w'.Plenty t k
  cold {A : Cold P} : w.Rich s A.slots → (A.slots.size : ℝ) ≤ t →
    w'.cold A ≤ w.cold A
  wire {K I : Shape P.g} {x : Bundle P.W (K.prod I)} {i : Bundle P.W I} :
    w.Rich s (x.slots.prod i.slots) → ((x.slots.prod i.slots).size : ℝ) ≤ t →
    w'.wire x i ≤ w.wire x i

variable {w' w'' : P.Wallet} {d e s t u : ℝ} {l m : P.Lot}

theorem Preserves.rich (h : w.Preserves s w' t) (g : w.Rich s l) : w'.Rich t l :=
  g.map fun _ => h.plenty

theorem preserves_self (w : P.Wallet) (h : t ≤ s) : w.Preserves s w t where
  le := h
  plenty g := g.mono h
  cold _ _ := le_rfl
  wire _ _ := le_rfl

theorem Preserves.trans (h : w.Preserves s w' t) (h' : w'.Preserves t w'' u) :
    w.Preserves s w'' u where
  le := h'.le.trans h.le
  plenty g := h'.plenty (h.plenty g)

  cold g sz := (h'.cold (h.rich g) sz).trans (h.cold g (sz.trans h'.le))
  wire g sz := (h'.wire (h.rich g) sz).trans (h.wire g (sz.trans h'.le))

theorem Move.preserves (mv : w.Move l w') (has : w.Has l) (le : t ≤ s)
    (spare : ∀ k, w.Plenty s k → ¬k.Native → t + needs l k ≤ w.shelf k) :
    w.Preserves s w' t := by
  have pair {m} (r : w.Rich s m) (sz : (m.size : ℝ) ≤ t) : w.Has (l.prod m) := by
    intro k nk
    rw [needs_prod]
    by_cases e : needs m k = 0
    · rw [e,add_zero]; exact has k nk
    (have hc0 := (needs_le_size m k); have hc1 := (spare k (r.key (Nat.pos_of_ne_zero e)) nk); have hc2 := (sz); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); linarith)
  exact {
    le := le
    plenty := fun {k} h => ⟨h.hero,fun nk => by (have hc0 := (spare k h nk); have hc1 := (mv.shelf k); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); linarith)⟩
    cold := fun r sz => mv.cold _ (pair r sz)
    wire := fun r sz => mv.wire _ _ (pair r sz)
  }

theorem Move.preserves_rich (mv : w.Move l w') (has : w.Has l) (r : w.Rich s l)
    (low : t + l.size ≤ s) :
    w.Preserves t w' t := by
  refine mv.preserves has le_rfl (fun k p nk => ?_)
  by_cases e : needs l k = 0
  · simpa [e] using p.le nk
  (have hc0 := ((r.key (Nat.pos_of_ne_zero e)).le nk); have hc1 := (needs_le_size l k); have hc2 := (low); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); linarith)

structure Gap (w : P.Wallet) (d : ℝ) (w' : P.Wallet) : Prop where
  nn : 0 ≤ d
  preserves {s t : ℝ} : t + d ≤ s → w.Preserves s w' t

theorem gap_refl (w : P.Wallet) : w.Gap 0 w :=
  ⟨le_rfl, fun le => w.preserves_self (by rwa [add_zero] at le)⟩

theorem Gap.trans (h : w.Gap d w') (g : w'.Gap e w'') :
    w.Gap (d+e) w'' where
  nn := add_nonneg h.nn g.nn
  preserves {s t} le :=
    (h.preserves (t := t+e) (by (have hc0 := (le); (try rify at hc0); (try rify); (try push_cast at *); linarith))).trans (g.preserves le_rfl)

theorem Gap.mono (h : w.Gap d w') (de : d ≤ e) : w.Gap e w' :=
  ⟨h.nn.trans de, fun le => h.preserves (by (have hc0 := (de); have hc1 := (le); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); linarith))⟩

theorem Gap.zero_trans (h : w.Gap 0 w') (g : w'.Gap 0 w'') : w.Gap 0 w'' := by
  simpa using h.trans g

theorem Gap.zero_preserves (h : w.Gap 0 w') (s : ℝ) : w.Preserves s w' s :=
  h.preserves (add_zero s).le

theorem Move.gap (mv : w.Move l w') (h : w.Has l) : w.Gap l.size w' where
  nn := Nat.cast_nonneg _
  preserves le := mv.preserves h (by (have hc0 := (le); have hc1 := (Nat.cast_nonneg (α := ℝ) l.size); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); linarith))
    (fun k p nk => by (have hc0 := (needs_le_size l k); have hc1 := (p.le nk); have hc2 := (le); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); linarith))

theorem Move.gap_special (mv : w.Move l w') (h : w.Has l) (sp : Special l) :
    w.Gap 0 w' where
  nn := le_rfl
  preserves le := mv.preserves h (by rwa [add_zero] at le) (fun k p nk => by
    (have hc0 := (sp.unused nk p.hero); have hc1 := (p.le nk); have hc2 := (le); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); linarith))

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end
end
