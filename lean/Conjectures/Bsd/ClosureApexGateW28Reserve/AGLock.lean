import Mathlib.Tactic.Rify
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGScaleBounds
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Mathlib.Algebra.BigOperators.Field

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Inv.API.DPI -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {K : Clock} {p : Db α K}

namespace Tape

variable {P Q : Ports} {c d : Ctx α}

theorem tap_pair (c : Ctx α) {X Y : Type} (a : ℝ) (f : c.Ω → X) (g : c.Ω → Y) :
    (tap c a f : Tape c P).scene.Stitch
      (tap c a g : Tape c Q).scene
      (tap c a (fun v => (f v,g v)) : Tape c P).scene := by
  have hx := (stitch_zero (tap c a f : Tape c P)).up (Q := Q) le_rfl (zero_le_tap c a g)
  have hy := (tap_stitch (P := P) (Q := Q) a g).up (zero_le_tap c a f) le_rfl
  refine (hx.add hy).down ?_
  rw [tap_scene]
  refine Test.add_le.mpr ⟨(zero_le_tap c a f).trans Test.fst_le,?_⟩
  exact Test.exact_le.mpr fun _ _ h => Prod.ext
    (h.eq ((tap_read c a f).trans Test.fst_le))
    (h.eq ((tap_read c a g).trans Test.snd_le))

theorem unmix {X Z : Type} (a : ℝ) (ha : 0 ≤ a)
    (f : (c.prod d).Ω → X) (h : c.Ω → Z)
    (recoverFirst : ∀ u v, f u = f v → h u.1 = h v.1)
    (inj : ∀ u v, f u = f v → u.1 = v.1 → u.2 = v.2) :
    (tap _ a f : Tape _ P).scene.Stitch
      ((0 : Tape c Q).prod (step d (-a))).scene
      ((tap c a h).prod 0).scene := by
  let l := (tap _ a f : Tape _ P).scene
  let r := ((0 : Tape c Q).prod (step d (-a))).scene
  let fst (u : (c.prod d).Ω) := u.1
  let snd (u : (c.prod d).Ω) := u.2
  have bot : Test.exact 0 fst ≤ r := by
    unfold r
    rw [prod_scene]
    exact (Test.pull_mono (zero_read c id) fst).trans Test.fst_le
  have btm : Test.exact (-a) snd ≤ r := by
    unfold r
    rw [prod_scene]
    exact (Test.pull_mono (step_read d (-a) id) snd).trans Test.snd_le
  have rf : Test.exact (-a) f ≤ r := by
    refine Test.exact_le.mpr fun _ _ g => congrArg f ?_
    exact Prod.ext (g.eq ((Test.exact_mono (neg_nonpos.mpr ha)).trans bot)) (g.eq btm)
  have lf : Test.exact a f ≤ l := tap_read _ _ _
  have lh : Test.exact a (h ∘ fst) ≤ l :=
    Test.exact_le.mpr fun _ _ g => recoverFirst _ _ (g.eq lf)
  have rh : Test.exact 0 (h ∘ fst) ≤ r :=
    Test.exact_le.mpr fun _ _ g => congrArg h (g.eq bot)

  have sh := Test.Stitch.tap a 0 lh rh (add_zero a).symm.le
  have sf := Test.Stitch.tap a (-a) lf rf (add_neg_cancel a).symm.le
  have lf0 : Test.exact 0 fst ≤ l :=
    (zero_read _ _).trans (zero_le_tap _ _ _)
  have s0 := Test.Stitch.tap 0 0 lf0 bot (add_zero 0).symm.le
  have s1 : l.Stitch r (Test.exact 0 snd) :=
    (sf.add s0).down (Test.exact_le.mpr fun _ _ g => inj _ _ (g.eq Test.fst_le) (g.eq Test.snd_le))
  rw [prod_scene (tap c a h),tap_scene c,Test.add_pull]
  exact ((s0.down (Test.pull_mono (step_le c 0) fst)).add sh).add
    (s1.down (Test.pull_mono (step_le d 0) snd))

end Tape

namespace Db

theorem LocalCore.dpi {c d : Ctx α} (h : p.LocalCore (c.prod d))
    (v) {X Y Z : Type}
    (z : c.Ω → Z) (f : (c.prod d).Ω → X) (g : (c.prod d).Ω → Y)
    (recoverFirst : ∀ u v, f u = f v → g u = g v → z u.1 = z v.1)
    (inj : ∀ u v, g u = g v → u.1 = v.1 → u.2 = v.2)
    (a : ℝ) (ha : 0 ≤ a) :
    p.fare v ((Tape.tap c a z).prod (0 : Tape d _)) ≤
    p.fare v (Tape.tap _ a f) + p.fare none (Tape.tap _ a g) +
    p.fare none ((0 : Tape c _).prod (Tape.step d (-a))) := by
  have h1 := h.merge (v := v) (Tape.tap_pair _ a f g)
  have h2 := h.merge (v := v) (Tape.unmix a ha (fun u => (f u,g u)) z
    (fun _ _ e => recoverFirst _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
    (fun _ _ e => inj _ _ (Prod.mk.inj e).2))
  exact h2.trans (add_le_add h1 le_rfl)

end Db
end OAI.NumberTheory.EllipticRank.Gems
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Bounds -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w) {c d : Ctx P.W.Sym}

include hw

theorem zero_right (v) (x : Tape c (P.K.ports v))
    (h : w.Has (c.toSlotList.prod d.toSlotList)) :
    w.q.fare v (x.prod (0 : Tape d _)) = w.q.fare v x :=
  hw.noop v x.block d h

theorem zero_left (v) (x : Tape d (P.K.ports v))
    (h : w.Has (c.toSlotList.prod d.toSlotList)) :
    w.q.fare v ((0 : Tape c _).prod x) = w.q.fare v x :=
  ((Block.prod_comm (.noop c) x.block).cost hw.invariant).trans
    (hw.noop _ _ _ h.swap)

theorem cost_nil (v) : w.q.cost v .nil = 0 :=
  (hw.core _ (show w.Has (Block.nil (P := P.K.ports v)).c.toSlotList from w.has_nil)).zero v

theorem cold_nil : w.cold .nil = 0 := hw.cost_nil _

theorem cold_same {A B : Cold P} (h : A.Same B) : w.cold A = w.cold B :=
  h.cost hw.invariant

theorem fare_sub (x : Tape c Clock.dry) (y : Tape d Clock.dry)
    (h : w.Has (c.toSlotList.prod d.toSlotList)) :
    w.q.fare none (x.prod y) ≤ w.q.fare none x + w.q.fare none y := by
  have t := (hw.core (c.prod d) h).merge (v := none)
    (Tape.prod_stitch (Tape.stitch_zero x) (Tape.zero_stitch y))
  rwa [hw.zero_right _ _ h, hw.zero_left _ _ h] at t

theorem cold_sub (A B : Cold P)
    (h : w.Has (A.slots.prod B.slots)) :
    w.cold (A.prod B) ≤ w.cold A + w.cold B :=
  hw.fare_sub A.tape B.tape h

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Gems.Block

variable {W : Type*} {α : W → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
variable {ι : Type} [Fintype ι]

theorem sum_compare (A : ι → Block α P) (f : Block α P → ℝ) (g : ι → ℝ)
    (congr : ∀ X Y : Block α P, X.Same Y → f X = f Y)
    (step : ∀ (i : ι) (X : Block α P),
      (X.slots.prod (A i).slots).bag ≤ (pi A).slots.bag →
      f (X.prod (A i)) ≤ f X + g i) :
    f (pi A) ≤ f nil + ∑ i, g i := by
  classical
  suffices h : ∀ (s : Finset ι) (X : Block α P), X.pile = ∑ i ∈ s, (A i).pile →
      X.slots.bag ≤ (pi A).slots.bag → f X ≤ f nil + ∑ i ∈ s, g i from
    h _ _ (pi_pile _) le_rfl
  intro s
  induction s using Finset.induction with
  | empty =>
    intro X e _
    rw [Finset.sum_empty] at e ⊢
    rw [congr X _ (pile_eq.mp (e.trans nil_pile.symm)),add_zero]
  | @insert i s hi ih =>
    intro X e b
    let Y := (∑ j ∈ s, (A j).pile).out

    have ey : Y.pile = _ := Pile.pile_out _
    have r : X.Same (Y.prod (A i)) := pile_eq.mp (by
      rw [e,Finset.sum_insert hi,prod_pile,ey,add_comm])
    rw [r.bag,slots_prod] at b
    rw [congr X _ r, Finset.sum_insert hi,add_comm (g i), ← add_assoc]
    refine (step _ _ b).trans (add_le_add (ih Y ey ?_) le_rfl)
    exact le_trans (by rw [SlotList.bag_prod]; exact le_self_add) b

theorem sum_lower (A : ι → Block α P) (f : Block α P → ℝ) (g : ι → ℝ)
    (congr : ∀ X Y : Block α P, X.Same Y → f X = f Y)
    (step : ∀ (i : ι) (X : Block α P),
      (X.slots.prod (A i).slots).bag ≤ (pi A).slots.bag →
      f X + g i ≤ f (X.prod (A i))) :
    f nil + ∑ i, g i ≤ f (pi A) := by
  have h := sum_compare A (fun X => -f X) (fun i => -g i)
    (fun X Y h => congrArg _ (congr X Y h))
    (fun i X b => by rw [← neg_add]; exact neg_le_neg (step i X b))
  rwa [Finset.sum_neg_distrib, ← neg_add, neg_le_neg_iff] at h

end OAI.NumberTheory.EllipticRank.Gems.Block

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet} {ι : Type} [Fintype ι]

theorem cold_pi (hw : Sound E w) (A : ι → Cold P) (h : w.Has (Block.pi A).slots) :
    w.cold (.pi A) ≤ ∑ i, w.cold (A i) := by
  have t := Block.sum_compare A w.cold (fun i => w.cold (A i))
    (fun _ _ => hw.cold_same)
    (fun _ _ b => hw.cold_sub _ _ (h.sub b))
  rwa [hw.cold_nil,zero_add] at t

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Blank -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Tape

abbrev peg (α : W → Type) (u : W) (a : ℝ) {P : Ports} : Block α P :=
  (step (.single α u) a).block

theorem blank_peg (c : Ctx α) (s : c.I → ℝ) (P : Ports) :
    (blank c s : Tape c P).block.Same
      (.pi (fun i => peg α (c.slot i) (s i))) := by
  let A (i : c.I) : Block α P := peg α (c.slot i) (s i)
  let r : c.Reindex (Block.pi A).c :=
    ⟨(⟨fun i => ⟨i,()⟩,fun i => i.1,fun _ => rfl,fun _ => rfl⟩ :
      c.I ≃ (Block.pi A).c.I),
      c.symbols,fun _ => rfl,fun _ _ => rfl⟩
  have h : (Block.pi A).t = 0 :=
    Finset.sum_eq_zero (f := fun i => (A i).t.pull
      (fun x : (Block.pi A).c.Ω => x i)) fun _ _ => rfl
  exact Block.Same.of_eq r (fun _ => rfl) (show 0 = (Block.pi A).t.pull r.b by rw [h]; rfl)

end Tape

end OAI.NumberTheory.EllipticRank.Gems
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w)
include hw

theorem blank_bound (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    (s : c.I → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    w.q.fare none (.blank c s) ≤ ∑ i, (s i * wrate (c.slot i) + werr (c.slot i)) := by
  have r := Tape.blank_peg c s Clock.dry
  apply le_trans (hw.cold_same r).le
  exact (hw.cold_pi _ (h.of_bag r.symm.bag)).trans
    (Finset.sum_le_sum fun i _ => hw.rate _ (h.slot i) _ (hs i))

theorem step_unit (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    (a : ℝ) (ha : |a| ≤ 1) :
    w.q.fare none (.step c a) ≤ a * c.total wrate + c.total werr := by
  unfold SlotList.total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact hw.blank_bound _ h _ (fun _ => ha)

theorem step_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (a : ℝ) :
    w.q.fare none (.step c a) ≤ a * c.total wrate + |a| * c.total werr := by
  obtain ⟨d,hd,e⟩ : ∃ d : ℝ, |d| ≤ 1 ∧ |a| * d = a := by
    rcases le_total 0 a with u|u
    · exact ⟨1,by simp,by rw [abs_of_nonneg u,mul_one]⟩
    · exact ⟨-1,by simp,by rw [abs_of_nonpos u]; simp⟩

  have f := (hw.core _ h).fare_step _ d (abs_nonneg a)
  rw [e] at f
  rw [f]
  exact (mul_le_mul_of_nonneg_left (hw.step_unit c h d hd) (abs_nonneg a)).trans
    (by rw [mul_add, ← mul_assoc, e])

theorem step_range (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (a : ℝ) :
    |w.q.fare none (.step c a) - a * c.total wrate| ≤ |a| * c.total werr := by
  have j := hw.core _ h
  have t := j.merge (v := none) (Tape.step_stitch c a (-a) 0 (add_neg_cancel a).ge)
  rw [show Tape.step (P := P.K.ports none) c 0 = 0 from rfl,j.fare_zero] at t
  have lo := hw.step_upper c h (-a)
  rw [abs_neg] at lo
  (have hc0 := (t); have hc1 := (lo); have hc2 := (hw.step_upper c h a); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith))

theorem tap_nn (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (f : c.Ω → X) (a : ℝ) :
    0 ≤ w.q.fare v (.tap c a f) :=
  (hw.core _ h).fare_zero v ▸ hw.invariant.fare_mono (Tape.zero_le_tap c a f)

theorem tap_cool (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (f : c.Ω → X) (a : ℝ) :
    w.q.fare v (.tap c a f) ≤ w.q.fare none (.tap c a f) := by
  have j := hw.core _ h
  have t := j.merge (v := v) (Tape.tap_stitch a f)
  rwa [j.fare_zero,zero_add] at t

theorem tap_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) (a : ℝ) (ha : 0 ≤ a) :
    w.q.fare none (.tap c a f) ≤ a * (c.total wrate + c.total werr) := by
  have s := hw.step_upper c h a
  rw [abs_of_nonneg ha,← mul_add] at s
  refine (hw.invariant.fare_mono ?_).trans s
  rw [Tape.tap_scene]
  exact Test.add_le.mpr ⟨(Tape.step_le c 0).trans
    ((Test.exact_mono ha).trans (Tape.step_read ..)),Tape.step_read ..⟩

theorem ent_nn (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) :
    0 ≤ w.q.ent c f :=
  hw.tap_nn c h none f 1

theorem ent_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) :
    w.q.ent c f ≤ c.total wrate + c.total werr :=
  (hw.tap_upper c h f 1 zero_le_one).trans_eq (one_mul _)

theorem ent_full (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) :
    |w.q.ent c id - c.total wrate| ≤ c.total werr := by
  apply abs_le.mpr
  constructor
  · have lo := (abs_le.mp (hw.step_range c h 1)).1
    rw [one_mul,abs_one,one_mul] at lo
    have up : w.q.fare none (.step c 1) ≤ w.q.fare none (.tap c 1 id) :=
      hw.invariant.fare_mono ((Tape.step_le ..).trans (Tape.tap_read ..))

    exact lo.trans (sub_le_sub up le_rfl)
  · exact sub_le_iff_le_add'.mpr (hw.ent_upper c h id)

theorem full_range {α : Shape P.g} (x : Bundle P.W α) (h : w.Has x.slots) :
    |w.q.full x - wr x| ≤ we x :=
  hw.ent_full x.ctx h

theorem rate_range (s : P.W.Slot) (h : w.Has (.single s)) :
    |w.q.rate s - wrate s| ≤ werr s := by
  have t := hw.ent_full (.single _ s) h
  rw [Ctx.slots_single,SlotList.total_single,SlotList.total_single] at t
  exact t

theorem rate_nn (s : P.W.Slot) (h : w.Has (.single s)) :
    0 ≤ w.q.rate s :=
  hw.ent_nn _ h id

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Exchange -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w) {α : Shape P.g}

include hw

theorem tap_const (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (a : ℝ) (f : c.Ω → X) (hf : ∀ u v, f u = f v) :
    w.q.cost v (c.tap a f) = 0 :=
  ((Block.Same.tap_noop a f hf).cost hw.invariant).trans ((hw.core _ h).zero _)

theorem ent_diff (x y : Bundle P.W α) :
    w.q.ent (x.ctx.prod y.ctx) (Bundle.Delta α) = w.q.diff x y :=
  Block.Same.cost (v := none) (Bundle.diff_tap x y).symm hw.invariant

theorem exchange {c : Ctx P.W.Sym} (y : Bundle P.W α)
    (avail : w.Has (c.toSlotList.prod y.slots)) (v) {X Y Z : Type}
    (z : c.Ω → Z) (f : (c.prod y.ctx).Ω → X) (g : (c.prod y.ctx).Ω → Y)
    (recoverFirst : ∀ u v, f u = f v → g u = g v → z u.1 = z v.1)
    (inj : ∀ u v, g u = g v → u.1 = v.1 → u.2 = v.2)
    (a : ℝ) (ha : 0 ≤ a) :
    w.q.cost v (c.tap a z) ≤ w.q.cost v ((c.prod y.ctx).tap a f) +
      a * (w.q.ent (c.prod y.ctx) g - wr y + we y) := by
  have j := hw.core (c.prod y.ctx) avail

  have h := j.dpi v z f g recoverFirst inj a ha
  rw [hw.zero_right v _ (d := y.ctx) avail, hw.zero_left _ _ (c := c) avail, j.fare_tap a ha] at h
  have r : w.q.fare none (.step y.ctx (-a)) ≤ -a * wr y + a * we y := by
    have t := hw.step_upper y.ctx avail.right (-a)
    rw [abs_neg,abs_of_nonneg ha] at t
    exact t
  change w.q.fare v (.tap c a z) ≤ w.q.fare v (.tap (c.prod y.ctx) a f) + _
  (have hc0 := (h); have hc1 := (r); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith))

theorem contaminate (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) (v)
    {X : Type} (f : α.Label → X)
    (add : ∀ x₁ x₂ y₁ y₂ : α.Label, f y₁ = f y₂ → x₁-y₁ = x₂-y₂ → f x₁ = f x₂)
    (a : ℝ) (ha : 0 ≤ a) :
    w.q.cost v (x.read a f) ≤ w.q.cost v (y.read a f) +
      a * (w.q.diff x y - wr y + we y) := by
  have inj (u v : α.Label × α.Label)
      (e : Bundle.Delta α u = Bundle.Delta α v) (l : u.1 = v.1) : u.2 = v.2 := by
    unfold Bundle.Delta at e
    rw [l] at e
    exact sub_right_injective e
  have t := hw.exchange (c := x.ctx) y h v f (f ∘ Prod.snd) (Bundle.Delta α)
    (fun _ _ => add _ _ _ _) inj a ha
  rw [hw.ent_diff, (Block.Same.tap_snd x.ctx (d := y.ctx) a f).cost hw.invariant] at t

  exact t.trans_eq (congrArg (· + _)
    (hw.zero_left v (.tap y.ctx a f) (c := x.ctx) h))

theorem diff_lower (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    wr y - we y ≤ w.q.diff x y := by
  let f : α.Label → Unit := fun _ => ()
  have t := hw.contaminate x y h none f (fun _ _ _ _ _ _ => rfl) 1 zero_le_one
  have e : w.q.cost none (x.read 1 f) = 0 :=
    hw.tap_const x.ctx h.left _ 1 f (fun _ _ => rfl)
  have e' : w.q.cost none (y.read 1 f) = 0 :=
    hw.tap_const y.ctx h.right _ 1 f (fun _ _ => rfl)
  (have hc0 := (t); have hc1 := (e); have hc2 := (e'); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith))

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Fog -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

theorem Sound.fog (hw : Sound E w) {α : Shape P.g} (x y : Bundle P.W α)
    (d : Ctx P.W.Sym)
    (h : w.Has ((x.slots.prod y.slots).prod d.toSlotList))
    {X : Type} (f : α.Label × d.Ω → X)
    (recoverFirst : ∀ (u v : α.Label × d.Ω) a b,
      f (a,u.2) = f (b,v.2) → u.1 - a = v.1 - b → f u = f v) :
    w.q.ent (x.ctx.prod d) f ≤ w.q.ent (y.ctx.prod d) f +
      (w.q.diff x y - wr y + we y) := by
  have h' : w.Has ((x.slots.prod d.toSlotList).prod y.slots) :=
    h.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  have h'' : w.Has ((y.slots.prod d.toSlotList).prod x.slots) :=
    h.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  let c := (x.ctx.prod d).prod y.ctx
  let z (u : c.Ω) := f (u.2,u.1.2)
  let g (u : c.Ω) := Bundle.Delta α (u.1.1,u.2)
  have inj (u v : (α.Label × d.Ω) × α.Label) (e : g u = g v) (l : u.1 = v.1) :
      u.2 = v.2 := by
    change u.1.1 - u.2 = v.1.1 - v.2 at e
    rw [l] at e; exact sub_right_injective e

  let r : c.Reindex (x.ctx.prod (y.ctx.prod d)) :=
    (Ctx.Reindex.assoc ..).trans (.prod (.refl _) (.swap d y.ctx))
  have hz : w.q.cost none (c.tap 1 z) = w.q.ent (y.ctx.prod d) f :=
    (Block.Same.tap r 1 z (f ∘ Prod.snd) (fun _ _ => Iff.rfl) |>.trans
      (Block.Same.tap_snd x.ctx (d := y.ctx.prod d) 1 f)).cost (v := none) hw.invariant |>.trans
      (hw.zero_left none (.tap (y.ctx.prod d) 1 f) (c := x.ctx) h''.swap)
  let r' : c.Reindex ((x.ctx.prod y.ctx).prod d) :=
    r.trans (Ctx.Reindex.assoc ..).symm
  have hg : w.q.ent c g = w.q.diff x y :=
    (Block.Same.tap r' 1 g (Bundle.Delta α ∘ Prod.fst) (fun _ _ => Iff.rfl) |>.trans
      (Block.Same.tap_fst (c := x.ctx.prod y.ctx) 1 (Bundle.Delta α) d)).cost
      (v := none) hw.invariant |>.trans (hw.noop _ _ _ h) |>.trans (hw.ent_diff _ _)
  have t := hw.exchange (c := x.ctx.prod d) y h' none f z g
    (fun u v => recoverFirst u.1 v.1 u.2 v.2) inj 1 zero_le_one
  rw [hz,hg,one_mul] at t
  exact t

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Inv.Coupon
open Gems OAI.NumberTheory.RankCircuits.Flow
open scoped BigOperators

variable {g : Grid} {C : Catalog.{0,0} g} {r : Roll}
variable {W : Catalog g}

abbrev saw (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : Bundle W d.src) (t : r.Ω) : Block W.Sym Clock.dry :=
  (x.ctx.prod (ρ.ctx d.noise.ctx)).tap 1 (fun u j => d.test t (u.1 j, u.2 j))

theorem slots_saw (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : Bundle W d.src) (t : r.Ω) :
    (d.saw ρ x t).slots = x.slots.prod (d.noise.slots.map ρ.slot) := rfl

theorem ask_eq {K : Clock} (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (p : Db W.Sym K) (x : Bundle W d.src) :
    d.ask ρ p x = 𝔼 t, p.cost none (d.saw ρ x t) :=
  rfl

end OAI.NumberTheory.EllipticRank.Inv.Coupon

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

theorem ask (hw : Sound E w) (d : Coupon P.C P.roll) (x y : Bundle P.W d.src)
    (h : w.Has (x.slots.prod y.slots)) :
    d.ask P.supply w.q x ≤ d.ask P.supply w.q y + (w.q.diff x y - wr y + we y) := by
  unfold Coupon.ask
  rw [← Finset.expect_const (s := (Finset.univ : Finset P.roll.Ω)) Finset.univ_nonempty
    (w.q.diff x y - wr y + we y), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ =>
    hw.fog x y _ (h.fresh d.noise.slots) _ ?_
  let f (u : d.src.Label × d.fog.Label) (j) := d.test t (u.1 j, u.2 j)

  have sub (u v) : f (u-v) = f u - f v :=
    funext fun j => map_sub (d.test t) (u.1 j,u.2 j) (v.1 j,v.2 j)
  change ∀ (u v : d.src.Label × d.fog.Label) a b,
    f (a,u.2) = f (b,v.2) → u.1 - a = v.1 - b → f u = f v
  intro u v a b h1 h2
  have e : u - (a,u.2) = v - (b,v.2) :=
    Prod.ext h2 (by simp)
  have h := congrArg f e
  rw [sub,sub,h1] at h
  exact sub_left_injective h

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.BatchAsk -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Coupon
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {g : Grid} {C : Catalog.{0,0} g} {r : Roll} {ι : Type} [Fintype ι]
variable {W : Catalog g}

abbrev view (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : Bundle W d.src) :=
  x.ctx.prod (ρ.ctx d.noise.ctx)

abbrev see (d : Coupon C r) (t : r.Ω)
    (u : d.src.Label × d.fog.Label) : (d.dst t).Label :=
  fun j => d.test t (u.1 j,u.2 j)

theorem saw_pi (d : ι → Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : ∀ i, Bundle W (d i).src) (t : r.Ω) :
    ((pi d).saw ρ (.pi x) t).Same (.pi fun i => (d i).saw ρ (x i) t) := by
  let c i := (d i).view ρ (x i)
  let f (i) : (c i).Ω → _ := (d i).see t
  let reind : ((pi d).view ρ (.pi x)).Reindex (.pi c) :=
    .trans (.prod (Bundle.piView x) (.trans
      ((Bundle.piView fun i => (d i).noise).map ρ) (.mapPi ..)))
      (.distribute ..)
  refine (Block.Same.tap reind 1 ((pi d).see t) (fun u i => f i (u i)) ?_).trans
    (Block.Same.tap_pi 1 c f)
  intro u v
  constructor
  · intro h
    exact funext fun i => funext fun j => congrFun (congrFun h j) i
  · intro h
    exact funext fun j => funext fun i => congrFun (congrFun h i) j

end OAI.NumberTheory.EllipticRank.Inv.Coupon

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
open Gems
variable {P : Palette} {E : P.Extra} {w : P.Wallet}
variable {ι : Type} [Fintype ι]

theorem ask_pi (hw : Sound E w) (d : ι → Coupon P.C P.roll)
    (x : ∀ i, Bundle P.W (d i).src) (h : w.Has (Bundle.pi x).slots) :
    (Coupon.pi d).ask P.supply w.q (.pi x) ≤
      ∑ i, (d i).ask P.supply w.q (x i) := by
  simp_rw [Coupon.ask_eq]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun t _ => ?_
  have same := Coupon.saw_pi d P.supply x t
  rw [same.cost (v := none) hw.invariant]
  exact hw.cold_pi _ ((h.fresh (Coupon.pi d).noise.slots).of_bag same.symm.bag)

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.State -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bill

def claim (b : P.Bill) (w : P.Wallet) : ℝ :=
  (P.s.L * (wr b.target - we b.target) -
    2 * P.s.L * b.ticket.ask P.supply w.q b.target - b.ticket.S - b.fee) / (1 + P.s.disc)

theorem claim_mono {w w' : P.Wallet} (b : P.Bill)
    (le : b.ticket.ask P.supply w'.q b.target ≤ b.ticket.ask P.supply w.q b.target) :
    b.claim w ≤ b.claim w' := by
  unfold claim
  have hD : (0:ℝ) < 1 + P.s.disc := by linarith [P.s.disc_nn]
  rw [div_le_div_iff_of_pos_right hD]
  have := mul_le_mul_of_nonneg_left le (by linarith [P.s.L_pos] : (0:ℝ) ≤ 2 * P.s.L)
  linarith

def Owned (b : P.Bill) : Prop :=
  b.target.l.All (fun k => k.stamp.hero = true)

theorem Owned.held {b : P.Bill} (h : b.Owned) :
    b.target.l.All (fun k => ¬ k.Native) :=
  fun i n => by cases n.hero.symm.trans (h i)

theorem Owned.special {b : P.Bill} (h : b.Owned) :
    Special b.target.slots :=
  fun i => show (b.target.l.slot i).Native ∨ _ from Or.inr (h i)

end Bill

structure State (W : Bank E) where
  w : P.Wallet
  good : W.good w
  ink : w.ink ≤ P.s.H
  bill : P.Bill
  length : (bill.coupons.size : ℝ) ≤ P.s.H
  owned : bill.Owned
  has : w.Has bill.target.slots

namespace State

def pot (x : State W) : ℝ :=
  x.w.spent - x.bill.claim x.w +
  (x.w.ink + x.bill.coupons.size) / (P.s.T : ℝ) ^ 300

structure Below (x : State W) (d : ℝ) (y : State W) : Prop where
  gap : x.w.Gap d y.w
  pot : y.pot ≤ x.pot + d

variable {x y z : State W} {d e : ℝ}

theorem below_refl (x : State W) : x.Below 0 x := ⟨x.w.gap_refl, by simp⟩

theorem Below.nn (h : x.Below d y) : 0 ≤ d := h.gap.nn

theorem Below.trans (h : x.Below d y) (g : y.Below e z) :
    x.Below (d+e) z :=
  ⟨h.gap.trans g.gap, by (first | linarith [h.pot, g.pot] | (have hc0 := (h.pot); have hc1 := (g.pot); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))⟩

theorem Below.mono (h : x.Below d y) (le : d ≤ e) : x.Below e y :=
  ⟨h.gap.mono le, by (first | linarith [h.pot, le] | (have hc0 := (h.pot); have hc1 := (le); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))⟩

variable (x)

theorem sound : Sound E x.w := W.sound x.good

theorem covered : x.bill.claim x.w ≤ x.w.spent := by
  unfold Bill.claim
  have c := x.sound.cash _ x.length x.ink x.owned.held x.has
  have sp := x.sound.spent
  have fr := (abs_le.mp (x.sound.full_range _ x.has)).1
  have hD : (0:ℝ) < 1 + P.s.disc := by linarith [P.s.disc_nn]
  have m := mul_le_mul_of_nonneg_left
    (show wr x.bill.target - we x.bill.target ≤ x.w.q.full x.bill.target by linarith) P.s.L_pos.le
  rw [div_le_iff₀ hD]
  nlinarith [mul_nonneg sp P.s.disc_nn]

set_option maxRecDepth 4096 in
theorem pot_low :
    x.w.ink + x.bill.coupons.size ≤ x.pot * (P.s.T : ℝ)^300 := by
  have c := x.covered
  have hT := P.s.T_pow_pos 300
  unfold pot
  rw [add_mul, div_mul_cancel₀ _ hT.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr c) hT.le]

set_option maxRecDepth 4096 in
theorem nn : 0 ≤ x.pot := by
  have a := x.pot_low
  have b := x.sound.ink
  have hT := P.s.T_pow_pos 300
  have c : (0:ℝ) ≤ x.bill.coupons.size := Nat.cast_nonneg _
  by_contra hn
  push_neg at hn
  nlinarith [mul_neg_of_neg_of_pos hn hT]

def Safe : Prop := x.pot ≤ (P.s.R : ℝ)^100

variable {x}

set_option maxRecDepth 4096 in
theorem Safe.ink (h : x.Safe) : x.w.ink ≤ P.s.H / 2 := by
  have a := x.pot_low
  have hT := P.s.T_pow_pos 300
  have c : (0:ℝ) ≤ x.bill.coupons.size := Nat.cast_nonneg _
  have d := mul_le_mul_of_nonneg_right (show x.pot ≤ (P.s.R : ℝ)^100 from h) hT.le
  linarith [P.s.RT_le_H]

set_option maxRecDepth 4096 in
theorem Safe.length (h : x.Safe) : (x.bill.coupons.size : ℝ) ≤ P.s.H / 2 := by
  have a := x.pot_low
  have hT := P.s.T_pow_pos 300
  have b := x.sound.ink
  have d := mul_le_mul_of_nonneg_right (show x.pot ≤ (P.s.R : ℝ)^100 from h) hT.le
  linarith [P.s.RT_le_H]

structure Walk (x : State W) (l : P.Lot) (y : State W) : Prop where
  move : x.w.Move l y.w
  has : x.w.Has (l.prod x.bill.target.slots)
  bill : y.bill = x.bill

theorem Safe.walk (h : x.Safe) {l : P.Lot} {w' : P.Wallet} (good : W.good w')
    (mv : x.w.Move l w') (has : x.w.Has (l.prod x.bill.target.slots))
    (size : (l.size : ℝ) ≤ P.s.H / 2) :
    ∃ y : State W, y.w = w' ∧ x.Walk l y :=
  ⟨⟨w',good,by linarith [h.ink,mv.ink,size],x.bill,x.length,x.owned,mv.survive has⟩,
    rfl,mv,has,rfl⟩

variable {l : P.Lot}

theorem Walk.claim (h : x.Walk l y) :
    x.bill.claim x.w ≤ y.bill.claim y.w := by
  rw [h.bill]
  apply Bill.claim_mono
  rw [Coupon.ask_eq,Coupon.ask_eq]
  refine Finset.expect_le_expect fun t _ => h.move.cold _ ?_
  rw [Coupon.slots_saw]
  exact (h.has.fresh x.bill.ticket.noise.slots).of_bag (by simp only [SlotList.bag_prod,add_assoc])

set_option maxRecDepth 4096 in
theorem Walk.pot (h : x.Walk l y) :
    y.pot ≤ x.pot + (y.w.spent - x.w.spent) + l.size / (P.s.T : ℝ)^300 := by
  have c := h.claim
  have i := h.move.ink
  have b : (y.bill.coupons.size : ℝ) = x.bill.coupons.size := by rw [h.bill]
  have hT := P.s.T_pow_pos 300
  have e : (y.w.ink + y.bill.coupons.size) / (P.s.T : ℝ)^300 ≤
      (x.w.ink + x.bill.coupons.size) / (P.s.T : ℝ)^300 + l.size / (P.s.T : ℝ)^300 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hT.le
  unfold State.pot
  linarith

theorem Walk.pot_bill (h : x.Walk l y) :
    y.pot ≤ x.pot + l.bill + l.size / (P.s.T : ℝ)^300 := by
  linarith [h.pot, h.move.spent]

theorem Walk.below (h : x.Walk l y)
    (le : l.size * (P.s.M : ℝ)^5 ≤ d) :
    x.Below d y :=
  ⟨(h.move.gap h.has.left).mono
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (P.s.M_pow_one 5)).trans le),
    by
      have a := h.pot_bill
      have b := Lot.bill_le l
      have c := P.s.M4_add_one
      have z : (0:ℝ) ≤ l.size := Nat.cast_nonneg _
      have e : (l.size : ℝ) / (P.s.T : ℝ)^300 ≤ l.size := div_le_self z (P.s.T_pow_one 300)
      nlinarith [mul_le_mul_of_nonneg_left c z]⟩

set_option maxRecDepth 4096 in
theorem mini (x : State W) :
    ∃ y, x.Below 0 y ∧ ∀ z : State W, y.w.Gap 0 z.w → y.pot ≤ z.pot + 1 := by
  let S : Set ℝ := {r | ∃ y, x.Below 0 y ∧ y.pot = r}
  have ne : S.Nonempty := ⟨_, x, x.below_refl, rfl⟩
  have bd : BddBelow S := ⟨0, by rintro _ ⟨y,-,rfl⟩; exact y.nn⟩

  obtain ⟨_,⟨y,h,rfl⟩,lo⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + 1 by linarith)
  refine ⟨y,h,fun z g => ?_⟩
  by_contra! bad
  have hz : z.pot ∈ S :=
    ⟨z,⟨h.gap.zero_trans g,by (first | linarith [bad, h.pot] | (have hc0 := (bad); have hc1 := (h.pot); (try rify at hc0); (try rify at hc1); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))⟩,rfl⟩
  (first | linarith [bad, lo, csInf_le bd hz] | (have hc0 := (bad); have hc1 := (lo); have hc2 := (csInf_le bd hz); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))

end State

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Ready -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

def precision (P : Palette) (n : ℕ) : ℝ :=
  ((P.s.M : ℝ)^n)^4 / P.s.F

theorem prec_mono {m n : ℕ} (h : m ≤ n) : P.precision m ≤ P.precision n := by
  unfold precision
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (pow_nonneg (Nat.cast_nonneg _) _) (pow_le_pow_right₀ P.s.M_one h) 4) (Nat.cast_nonneg _)

theorem prec_low (P : Palette) (n : ℕ) : (P.s.F : ℝ)⁻¹ ≤ P.precision n := by
  refine le_trans ?_ (prec_mono (Nat.zero_le n))
  unfold precision; rw [pow_zero,one_pow,one_div]

set_option maxRecDepth 4096 in
theorem prec_high {n : ℕ} (h : n ≤ P.s.J) :
    P.precision n ≤ 1 / (P.s.T : ℝ)^500 := by
  refine (prec_mono h).trans ?_
  unfold precision; rw [← Nat.cast_pow]
  change (P.s.T : ℝ)^4 / P.s.F ≤ _
  rw [div_le_div_iff₀ P.s.F_pos (P.s.T_pow_pos 500), one_mul, ← pow_add]
  exact P.s.T_pow_le_F (by norm_num)

theorem prec_succ (P : Palette) (n : ℕ) :
    P.precision (n+1) = P.precision n * (P.s.M : ℝ)^4 := by
  unfold precision
  rw [pow_succ (P.s.M : ℝ) n,mul_pow,mul_div_right_comm]

structure Witness (w : P.Wallet) {K I : Shape P.g} (x : Bundle P.W (K.prod I))
    (img : Bool) (s : P.Stamp) : Prop where

  rate : |s.rate - (if img then w.q.proj x else wr x - w.q.proj x)| ≤
    1 / (P.s.T : ℝ)^400
  kernel (h : img = false) :
    w.q.minusK x (s.one K) ≤ wr x +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400
  image (h : img = true) :
    w.q.minusI (s.one I) x ≤ s.rate +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400
  wire (h : img = true) :
    w.wire x (s.one I) ≤ s.rate +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400

structure Ready (C : P.Cabinet) (μ : P.Mask) (x : State W) (d : ℝ) : Prop where
  deep : (P.s.T : ℝ)^300 ≤ d
  plenty {t} : C.Visible t → x.w.Plenty d (μ.port t)
  sharp {t} : C.Visible t → (μ.tag t).err ≤ P.precision t.depth
  witness {f} : C.Knows f → ∀ b, Witness x.w (μ.portfolio f.input) b (μ.tag (f.child b))

namespace Ready

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ}
variable (r : Ready C μ x d)
include r

theorem mono {e : ℝ} (low : (P.s.T : ℝ)^300 ≤ e) (le : e ≤ d) :
    Ready C μ x e :=
  ⟨low, fun h => (r.plenty h).mono le, r.sharp, r.witness⟩

variable {t : P.C.Tok} {l : SlotList P.C.tokens.Slot}

theorem rich (h : C.Fits l) :
    x.w.Rich d (l.map μ.play.slot) := by
  rw [Rich, SlotList.all_map]
  refine SlotList.All.imp h ?_
  rintro (_|_)
  · exact r.plenty
  · exact id

theorem has (h : C.Fits l) (size : (l.size : ℝ) ≤ d) :
    x.w.Has (l.map μ.play.slot) :=
  (r.rich h).has size

theorem port (ht : C.Visible t) : x.w.Has (.single (.key (μ.port t))) :=
  (r.plenty ht).has (by exact (P.s.T_pow_one 300).trans r.deep)

theorem err (ht : C.Visible t) : (μ.tag t).err ≤ 1 / (P.s.T : ℝ)^500 :=
  (r.sharp ht).trans (prec_high ht.good.2)

theorem slot_err (a : P.C.tokens.Slot) (ha : a.All C.Visible) :
    werr (μ.play.slot a) ≤ 1 / (P.s.T : ℝ)^500 := by
  cases a with
  | key t => exact r.err ha
  | aux _ => change P.s.dust ≤ _; exact P.s.dust_le_T (by norm_num)

theorem total_err (h : C.Fits l) :
    (l.map μ.play.slot).total werr ≤ l.size * (1 / (P.s.T : ℝ)^500) :=
  SlotList.total_bound fun i => r.slot_err _ (h i)

theorem cap (ht : C.Visible t) : x.w.q.rkey (μ.port t) ≤ t.shape.vol :=
  x.sound.cap _ (r.port ht)

theorem rate (ht : C.Visible t) :
    |x.w.q.rkey (μ.port t) - (μ.tag t).rate| ≤ 1 / (P.s.T : ℝ)^500 :=
  (x.sound.rate_range _ (r.port ht)).trans (r.err ht)

theorem rate_low (ht : C.Visible t) :
    -(1 / (P.s.T : ℝ)^500) ≤ (μ.tag t).rate := by
  have nn : 0 ≤ x.w.q.rkey (μ.port t) := x.sound.rate_nn _ (r.port ht)
  have a := abs_le.mp (r.rate ht)
  linarith [a.1, a.2]

theorem rate_high (ht : C.Visible t) :
    (μ.tag t).rate ≤ t.shape.vol + 1 / (P.s.T : ℝ)^500 := by
  have a := abs_le.mp (r.rate ht)
  linarith [a.1, a.2, r.cap ht]

theorem slot_le (a : P.C.tokens.Slot) (ha : a.All C.Visible) :
    wrate (μ.play.slot a) + werr (μ.play.slot a) ≤ (P.s.M : ℝ)^5 := by
  cases a with
  | key t =>
    change C.Visible t at ha
    change (μ.tag t).rate + (μ.tag t).err ≤ _
    linarith [r.rate_high ha, r.err ha, ha.good.vol, P.s.M_add_two, P.s.inv_T_le_one 500]
  | aux i =>
    change P.rate (.aux i) + P.s.dust ≤ _
    linarith [P.rate_le (.aux i), P.s.dust_le_one, P.s.M4_add_one]

theorem total_le (h : C.Fits l) :
    (l.map μ.play.slot).total wrate + (l.map μ.play.slot).total werr ≤
      l.size * (P.s.M : ℝ)^5 := by
  rw [← SlotList.total_add,SlotList.total_map]
  exact SlotList.total_bound fun i => r.slot_le _ (h i)

theorem diag (ht : C.Visible t) :
    x.w.q.diff (.single P.W (μ.port t)) (.single P.W (μ.port t)) ≤
      (μ.tag t).rate + t.shape.vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400 := by
  refine (x.sound.diag _ (r.plenty ht).hero ht.good.vol ?_).trans ?_

  · exact Rich.has (s := d) (fun _ => r.plenty ht)
      (by
        rw [SlotList.size_ofFamily,Fintype.card_fin]
        have := (P.s.T_le_pow (k := 300) (by norm_num)).trans r.deep
        push_cast; linarith [P.s.T_big])
  · change (μ.tag t).rate + P.s.G * ((μ.tag t).err + P.s.fee t.shape.vol) ≤ _
    have hG := P.s.G_real
    have e1 := mul_le_mul_of_nonneg_left (r.err ht) hG.le
    have d1 := mul_le_mul_of_nonneg_left (P.s.dust_le_T (k := 500) (by norm_num)) hG.le
    have k1 := P.s.G_T_small
    have k2 := P.s.G_vol_small t.shape.vol_nonneg
    unfold Scale.fee
    nlinarith

end Ready

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Marginal -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w)

include hw

theorem marginal (v) (A B : Block P.W.Sym (P.K.ports v))
    (h : w.Has (A.slots.prod B.slots))
    {a : ℝ} (ha : 0 ≤ a) (hc : B.Clamp a) :
    |w.q.cost v (A.prod B) - w.q.cost v A| ≤
      a * (B.slots.total wrate + B.slots.total werr) := by
  let t : Tape B.c Clock.dry := .step _ a
  let z : Tape B.c (P.K.ports v) := .step _ 0
  let x := A.tape
  let y := B.tape
  have j := hw.core (A.c.prod B.c) h
  have lo : y.scene.Stitch t.scene z.scene :=
    (Tape.step_stitch _ (-a) a 0 (neg_add_cancel a).ge).up (Tape.clamp_lower hc) le_rfl
  have up : z.scene.Stitch t.scene y.scene :=
    (Tape.step_stitch _ 0 a a (zero_add a).ge).down (Tape.clamp_upper hc)
  have q : w.q.fare none t ≤ a * (B.slots.total wrate + B.slots.total werr) := by
    have s := hw.step_upper B.c h.right a
    rw [abs_of_nonneg ha, ← mul_add] at s
    exact s
  have b := j.merge (v := v) (Tape.prod_stitch (Tape.stitch_zero x) lo)
  have c := j.merge (v := v) (Tape.prod_stitch (Tape.stitch_zero x) up)

  rw [show z = 0 from rfl, hw.zero_right v x h, hw.zero_left none t h] at b c
  change |w.q.fare v (x.prod y) - w.q.fare v x| ≤ _
  (first | linarith [b, c, q] | (have hc0 := (b); have hc1 := (c); have hc2 := (q); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))

theorem bound (v) (B : Block P.W.Sym (P.K.ports v)) (h : w.Has B.slots)
    {a : ℝ} (ha : 0 ≤ a) (hc : B.Clamp a) :
    |w.q.cost v B| ≤ a * (B.slots.total wrate + B.slots.total werr) := by
  have t := hw.marginal v .nil B
    (h.of_bag (by simp only [Block.slots_nil,SlotList.bag_prod,SlotList.bag_nil,zero_add])) ha hc
  rwa [(Block.nil_prod _).cost hw.invariant,hw.cost_nil,sub_zero] at t

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Gems.Block

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
variable {a b : ℝ} {A B : Block α P}

theorem Clamp.mono (h : A.Clamp a) (l : a ≤ b) : A.Clamp b :=
  ⟨fun i => (h.1 i).trans l, fun r m => (h.2 r m).trans l⟩

theorem Clamp.map (h : A.Clamp a) (ρ : Rename α β) : (A.map ρ).Clamp a := h

end OAI.NumberTheory.EllipticRank.Gems.Block
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Score -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace State

theorem settle (x : State W) {d : ℝ} (hd : 0 ≤ d) (f : State W → ℝ)
    (bd : ∀ y, x.Below d y → |f y| ≤ (P.s.T : ℝ)^20) :
    ∃ y, x.Below (d/4) y ∧ ∀ z, y.Below (d / (P.s.F : ℝ)^3) z →
      f y ≤ f z + (P.s.F : ℝ)⁻¹ := by
  by_contra! bad
  have loop (n : ℕ) (hn : n ≤ P.s.F^2) :
      ∃ y, x.Below (n*d / (P.s.F : ℝ)^3) y ∧ f y ≤ f x - n / (P.s.F : ℝ) := by
    induction n with
    | zero => exact ⟨x,x.below_refl.mono (by simp),by simp⟩
    | succ n ih =>
      obtain ⟨y,c,u⟩ := ih (by omega)
      obtain ⟨z,c',u'⟩ := bad y (c.mono (P.s.nat_mul_div_F3 (by omega) hd))
      refine ⟨z,(c.trans c').mono (by push_cast; apply le_of_eq; ring), ?_⟩
      push_cast
      rw [add_div, one_div]
      linarith
  obtain ⟨y,c,u⟩ := loop _ le_rfl
  rw [P.s.F2_div_F] at u
  have a := abs_le.mp (bd x (x.below_refl.mono hd))
  have b := abs_le.mp (bd y (c.mono (P.s.F2_mul_div_F3 hd)))
  have k := P.s.two_T20_lt_F
  linarith [a.1, a.2, b.1, b.2]

def value (x : State W) (μ : P.Mask) (A : P.QueryBlock) : ℝ :=
  x.w.cold (A.map μ.play)

end State

variable {C : P.Cabinet} {μ : P.Mask} {x y : State W} {d e : ℝ}

theorem Ready.small (r : Ready C μ x d) {l} (h : C.Small l) :
    x.w.Has (l.map μ.play.slot) := by
  refine r.has h.fits ?_
  have a : (l.size : ℝ) ≤ (P.s.M : ℝ)^5 := by exact_mod_cast h.size
  exact a.trans (P.s.M5_le_T300.trans r.deep)

theorem Ready.bound (r : Ready C μ x d) {A : P.QueryBlock} (h : C.Probe A) :
    |x.value μ A| ≤ (P.s.M : ℝ)^12 := by
  refine (x.sound.bound none (A.map μ.play) (r.small h.toSmall)
    (le_trans zero_le_one P.s.M_one) (h.clamp.map μ.play)).trans ?_
  rw [Block.slots_map]
  exact P.s.M_bound12 h.size (r.total_le h.fits)

theorem Ready.decreases (r : Ready C μ x d) {A : P.QueryBlock} (h : C.Small A.slots)
    (cheap : x.Below e y) (low : e ≤ d/2) :
    y.value μ A ≤ x.value μ A :=
  (cheap.gap.preserves (s := d) (t := d/2) (by linarith)).cold
    (r.rich h.fits) (by
      change (A.slots.size : ℝ) ≤ d/2
      have a : (A.slots.size : ℝ) ≤ (P.s.M : ℝ)^5 := by exact_mod_cast h.size
      have b := P.s.two_M5_le_T300
      have c := r.deep
      linarith)

structure Tower (C : P.Cabinet) (μ : P.Mask) (x : State W) (d : ℝ) : Prop where
  nn : 0 ≤ d
  below {y : State W} : x.Below d y → Ready C μ y d

namespace Tower

theorem ready (t : Tower C μ x d) : Ready C μ x d :=
  t.below (x.below_refl.mono t.nn)

end Tower

def Calm (μ : P.Mask) (x : State W) (d : ℝ) (A : P.QueryBlock) : Prop :=
  ∀ ⦃y z : State W⦄, x.Below d y → x.Below d z →
    y.value μ A ≤ z.value μ A + (P.s.F : ℝ)⁻¹

theorem Calm.sub {A : P.QueryBlock} (h : Calm μ x d A) (c : x.Below e y)
    {r : ℝ} (low : e+r ≤ d) : Calm μ y r A :=
  fun _ _ c₁ c₂ => h ((c.trans c₁).mono low) ((c.trans c₂).mono low)

theorem Tower.stabilize (t : Tower C μ x d) (scores : Finset P.QueryBlock)
    (card : scores.card ≤ P.s.T^10) (probe : ∀ A ∈ scores, C.Probe A) :
    ∃ y, x.Below (d/4) y ∧ ∀ A ∈ scores, Calm μ y (d / (P.s.F : ℝ)^3) A := by
  let f (z : State W) := ∑ A ∈ scores, z.value μ A
  have bd (z) (c : x.Below d z) : |f z| ≤ (P.s.T : ℝ)^20 := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ <|
      fun A a => (t.below c).bound (probe A a)).trans ?_)
    rw [nsmul_eq_mul]
    exact P.s.card_M12_le card
  obtain ⟨y,c,set⟩ := x.settle t.nn f bd
  have r := t.below (c.mono (by linarith [t.nn]))
  have low : d / (P.s.F : ℝ)^3 ≤ d/2 := by
    have := P.s.div_F3_le t.nn
    linarith [t.nn]
  refine ⟨y,c,?_⟩
  intro A a v z cv cz
  apply (r.decreases (probe A a).toSmall cv low).trans
  rw [← sub_le_iff_le_add']
  refine (Finset.single_le_sum (f := fun B => y.value μ B - z.value μ B)
    (fun B b => sub_nonneg.mpr (r.decreases (probe B b).toSmall cz low)) a).trans ?_
  rw [Finset.sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr (set z cz)

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Peel -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace State.Safe

variable {x : State W} {d r : ℝ}

theorem peel (sf : x.Safe) (A B : Cold P)
    (rich : x.w.Rich d (A.prod B).slots)
    (size : ((A.prod B).slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H) :
    ∃ y, x.Below r y ∧ x.w.cold A + y.w.cold B ≤ x.w.cold (A.prod B) := by
  have le : (A.slots.size : ℝ) ≤ d := by
    rw [Block.slots_prod,SlotList.size_prod] at size
    push_cast at size
    linarith [(Nat.cast_nonneg (α := ℝ) B.slots.size)]
  obtain ⟨w,good,mv,c⟩ := W.peel x.good A B (rich.has size)
  have has : x.w.Has (A.slots.prod x.bill.target.slots) :=
    ((rich.sub (by rw [Block.slots_prod,SlotList.bag_prod]; exact le_self_add)).combine
      x.has x.owned.special le).swap
  obtain ⟨y,rfl,h⟩ := sf.walk good mv has (by
    have d0 : 0 ≤ d := (Nat.cast_nonneg _).trans le
    have m := P.s.two_le_M5
    have k : 2 * d ≤ d * (P.s.M : ℝ)^5 := by nlinarith
    linarith)
  exact ⟨y,h.below ((mul_le_mul_of_nonneg_right le (by positivity)).trans room),c⟩

theorem peel_pi (sf : x.Safe) {ι : Type} [Fintype ι] (A : ι → Cold P)
    (rich : x.w.Rich d (Block.pi A).slots)
    (size : ((Block.pi A).slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H)
    (f : ι → ℝ)
    (price : ∀ i y, x.Below r y → f i ≤ y.w.cold (A i)) :
    ∑ i, f i ≤ x.w.cold (.pi A) := by
  refine le_trans ?_ (Block.sum_lower A _ f (fun _ _ => x.sound.cold_same) ?_)
  · rw [x.sound.cold_nil, zero_add]
  · intro i X h
    obtain ⟨y,b,c⟩ := sf.peel X (A i) (rich.sub h)
      ((Nat.cast_le.mpr (SlotList.size_mono h)).trans size) room low
    exact (add_le_add le_rfl (price i y b)).trans c

theorem loss (sf : x.Safe) (A : Cold P)
    (rich : x.w.Rich d A.slots) {n : ℕ} (hn : 2 ≤ n)
    (size : n * (A.slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H)
    (price : ∀ y, x.Below r y → x.w.cold A ≤ y.w.cold A + (P.s.F : ℝ)⁻¹) :
    x.w.loss A n ≤ 2 / (P.s.F : ℝ) := by
  have step (m : ℕ) (hm : m+1 ≤ n) :
      x.w.cold (A.copies m) + x.w.cold A ≤
        x.w.cold (A.copies (m+1)) + (P.s.F : ℝ)⁻¹ := by
    obtain ⟨y,b,c⟩ := sf.peel (A.copies m) A ((rich_pi (fun _ => rich)).prod rich) (by
      simp only [Block.slots_copies,Block.slots_prod,SlotList.size_prod,SlotList.size_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      have hm' : ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
      have k := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) A.slots.size)
      push_cast
      linarith) room low
    have e : ((A.copies m).prod A).Same (A.copies (m+1)) :=
      Block.pile_eq.mp (by simp [Block.copies,add_nsmul])

    rw [x.sound.cold_same e] at c
    linarith [price y b]
  unfold Wallet.loss
  have a := step (n-2) (by omega)
  have b := step (n-2+1) (by omega)
  rw [show n-2+1+1 = n by omega] at b
  exact max_le (div_nonneg zero_le_two P.s.F_pos.le) (by rw [div_eq_mul_inv]; linarith)

end State.Safe

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Seal -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

structure Seal (W : Bank E) (B : P.Book) where
  mask : P.Mask
  base : State W
  tower : Tower B.toCabinet mask base ((P.s.T : ℝ)^300)
  low : base.pot ≤ (P.s.R : ℝ)^30
  calm {A} : A ∈ B.atoms none → Calm mask base ((P.s.T : ℝ)^300) A
  minimum {x : State W} : base.w.Gap 0 x.w → base.pot ≤ x.pot + 1

namespace Seal
variable {B : P.Book}

def Near (s : Seal W B) (x : State W) : Prop :=
  s.base.Below ((P.s.T : ℝ)^200) x

set_option maxRecDepth 4096 in
theorem near_base (s : Seal W B) : s.Near s.base :=
  s.base.below_refl.mono (P.s.T_pow_pos 200).le

variable {s : Seal W B} {x y : State W}

namespace Near

variable (h : s.Near x)
include h

theorem below : s.base.Below ((P.s.T : ℝ)^200) x := h

theorem safe : x.Safe := by
  unfold State.Safe
  linarith [s.low, h.below.pot, P.s.R30_T200]

theorem full : s.base.Below ((P.s.T : ℝ)^300) x := h.below.mono (P.s.T_pow_mono (by norm_num))

theorem ready : Ready B.toCabinet s.mask x ((P.s.T : ℝ)^300) := s.tower.below h.full

theorem value_le {A} (a : A ∈ B.atoms none) (g : s.Near y) :
    x.value s.mask A ≤ y.value s.mask A + (P.s.F : ℝ)⁻¹ :=
  s.calm a h.full g.full

set_option maxRecDepth 4096 in
theorem peel {ι : Type} [Fintype ι] (A : ι → Cold P)
    (rich : x.w.Rich ((P.s.T : ℝ)^300) (Block.pi A).slots)
    (size : (Block.pi A).slots.size ≤ P.s.T^170)
    (f : ι → ℝ)
    (price : ∀ i y, s.base.Below ((P.s.T : ℝ)^300) y → f i ≤ y.w.cold (A i)) :
    ∑ i, f i ≤ x.w.cold (.pi A) :=
  h.safe.peel_pi (d := (P.s.T : ℝ)^170) (r := (P.s.T : ℝ)^180) A
    (rich.mono (P.s.T_pow_mono (by norm_num))) (by exact_mod_cast size) P.s.T170_M5
    (P.s.T_pow_le_H (by norm_num)) f
    (fun i z c => price i z ((h.below.trans c).mono (by
      have a := P.s.T_pow_mono (i := 200) (j := 299) (by norm_num)
      have b := P.s.T_pow_mono (i := 180) (j := 299) (by norm_num)
      have c := P.s.T_pow_pos 299
      have d : 2 * (P.s.T : ℝ)^299 ≤ (P.s.T : ℝ)^300 := by rw [pow_succ]; nlinarith [P.s.T_big]
      linarith)))

theorem atoms {ι : Type} [Fintype ι] {A : ι → P.QueryBlock}
    (atom : ∀ i, A i ∈ B.atoms none)
    (card : Fintype.card ι ≤ P.s.T^150) :
    |x.value s.mask (.pi A) - ∑ i, x.value s.mask (A i)| ≤ 1 / (P.s.T : ℝ)^400 := by
  let a i := (A i).map s.mask.play
  have e := Block.map_pi s.mask.play A
  have rich := (h.ready.rich (B.pi_fits atom)).sub e.symm.bag.le
  have size : (Block.pi a).slots.size ≤ P.s.T^170 :=
    Nat.le_trans (SlotList.size_mono e.symm.bag.le)
      (show (Block.pi A).slots.size ≤ _ from (B.pi_size atom).trans (P.s.card_M5_nat card))
  have lo := h.peel a rich size (fun i => x.w.cold (a i) - (P.s.F : ℝ)⁻¹)
    (fun i _ c => sub_le_iff_le_add.mpr (s.calm (atom i) h.full c))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
  have up := x.sound.cold_pi a (rich.has (by
    have a : ((Block.pi a).slots.size : ℝ) ≤ (P.s.T : ℝ)^170 := by exact_mod_cast size
    exact a.trans (P.s.T_pow_mono (by norm_num))))

  unfold State.value
  rw [x.sound.cold_same e]
  change |x.w.cold (.pi a) - ∑ i, x.w.cold (a i)| ≤ _
  have c1 : (Fintype.card ι : ℝ) ≤ (P.s.T : ℝ)^150 := by exact_mod_cast card
  have c2 := mul_le_mul_of_nonneg_right c1 (inv_nonneg.mpr P.s.F_pos.le)
  have c3 := P.s.T150_div_F
  rw [abs_le]; constructor <;> linarith

end Near

end Seal

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Mint -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

abbrev Task (P : Palette) := P.C.Fork × Bool

structure Feed (C : P.Cabinet) (f : P.C.Fork) : Prop where
  good : P.GoodFork f
  fits : C.Fits f.input.slots

abbrev printBlock (f : P.C.Fork) (b : Bool) : P.QueryBlock :=
  f.input.proj (if b then -1 else 0) (if b then 0 else 1)

structure Certified (μ : P.Mask) (f : P.C.Fork) (b : Bool)
    (x : State W) (d : ℝ) (s : P.Stamp) : Prop where
  plenty : x.w.Plenty d ⟨(f.child b).shape,s⟩
  sharp : s.err ≤ P.precision f.depth
  witness : Witness x.w (μ.portfolio f.input) b s

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ} {f : P.C.Fork}

theorem slots_blueprint {K I : Shape P.g} (u : Bundle P.W (K.prod I)) (b) :
    (blueprint u b).slots = u.slots := rfl

theorem slots_printBlock (f : P.C.Fork) (b) :
    (printBlock f b).slots = f.input.slots := rfl

theorem map_printBlock (μ : P.Mask) (f : P.C.Fork) (b) :
    (printBlock f b).map μ.play = blueprint (μ.portfolio f.input) b := rfl

theorem value_false (μ : P.Mask) (x : State W) (f : P.C.Fork) :
    x.value μ (printBlock f false) = x.w.q.proj (μ.portfolio f.input) := rfl

theorem Feed.small (h : Feed C f) : C.Small f.input.slots :=
  ⟨show f.src.size ≤ _ from h.good.size.trans (Nat.le_self_pow (by norm_num) _),h.fits⟩

theorem Feed.probe (h : Feed C f) (b) : C.Probe (printBlock f b) :=
  ⟨h.small, Bundle.clamp_proj _ _ _
    (by cases b <;> simp <;> exact_mod_cast P.s.M_one)
    (by cases b <;> simp <;> exact_mod_cast P.s.M_one)⟩

theorem Feed.vol (h : Feed C f) : (f.K.shape.prod f.I.shape).vol ≤ P.s.M := by
  rw [← Shape.vol_eq_of_iso f.e]
  exact h.good.vol

namespace Ready

variable (r : Ready C μ x d)
include r

theorem fork (h : Feed C f) :
    x.w.Rich d (μ.portfolio f.input).slots :=
  r.rich h.fits

theorem fork_err (h : Feed C f) :
    we (μ.portfolio f.input) ≤ P.s.M * P.precision (f.depth-1) := by
  unfold we
  simp only [Bundle.slots_eq,Mask.l_portfolio,Catalog.Fork.l_input,SlotList.total_map]
  change f.src.total (fun t => (μ.tag t).err) ≤ _
  have hv : f.src.All C.Visible := h.fits
  refine (SlotList.total_bound (r := P.precision (f.depth-1)) ?_).trans ?_
  · intro i
    exact (r.sharp (hv i)).trans (prec_mono (Nat.le_sub_one_of_lt (f.arg_lt i)))
  · have hp := P.prec_low (f.depth-1)
    have p0 : 0 ≤ P.precision (f.depth-1) := (inv_nonneg.mpr P.s.F_pos.le).trans hp
    have hs : (f.src.size : ℝ) ≤ P.s.M := by exact_mod_cast h.good.size
    exact mul_le_mul_of_nonneg_right hs p0

theorem batch_fines (h : Feed C f) (b : Bool) (sf : x.Safe)
    (u : ℕ) (big : P.s.T ≤ u)
    (le : u * (P.s.T : ℝ) ≤ d) (low : u * (P.s.T : ℝ) ≤ P.s.H)
    (calm : Calm μ x (u * (P.s.T : ℝ)) (printBlock f b)) :
    x.w.fines (μ.portfolio f.input) b (2*u) ≤ P.precision f.depth := by
  let A := blueprint (μ.portfolio f.input) b
  have size : A.slots.size ≤ P.s.M := h.good.size
  have rich : x.w.Rich (u * (P.s.M : ℝ)^2) A.slots :=
    (r.fork h).mono ((P.s.uM2_le_uT u).trans le)
  have loss := sf.loss A rich (show 2 ≤ 2*u by have := P.s.T_pos_nat; omega)
    (by
      have s1 : (A.slots.size : ℝ) ≤ P.s.M := by exact_mod_cast size
      have m2 : (2 : ℝ) ≤ P.s.M := by exact_mod_cast P.s.two_le_M
      have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      have k1 := mul_le_mul_of_nonneg_left s1 u0
      have k2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg u0 (Nat.cast_nonneg (α := ℝ) P.s.M))
      push_cast
      nlinarith)
    (P.s.uM7 u) low (fun y e =>
      calm (x.below_refl.mono (by positivity)) e)
  have depth := P.prec_succ (f.depth-1)
  rw [Nat.sub_add_cancel (show 1 ≤ f.depth by unfold Catalog.Fork.depth; omega)] at depth
  unfold Wallet.fines
  dsimp only [A] at loss
  rw [depth]
  have hp := P.prec_low (f.depth-1)
  have hF := P.s.F_pos
  have p0 : 0 ≤ P.precision (f.depth-1) := (inv_nonneg.mpr hF.le).trans hp
  have l2 : 2 / (P.s.F : ℝ) ≤ 2 * P.precision (f.depth-1) := by rw [div_eq_mul_inv]; linarith
  have du : P.s.dust ≤ P.precision (f.depth-1) := P.s.dust_le_inv_F.trans hp
  have wf := r.fork_err h
  exact P.s.G_mul_le_M4 p0 (by linarith)

end Ready

namespace Wallet.Production

variable {y z : State W} {n : ℕ} {b : Bool} {s : P.Stamp}

theorem certify (h : Production x.w (μ.portfolio f.input) b n y.w s)
    (good : P.GoodFork f)
    (fines : x.w.fines (μ.portfolio f.input) b n ≤ P.precision f.depth)
    (rich : y.w.Rich n (μ.portfolio f.input).slots)
    (p : y.w.Preserves n z.w d) (big : (P.s.T : ℝ) ≤ d)
    (delta : |x.value μ (printBlock f false) - z.value μ (printBlock f false)| ≤
      (P.s.F : ℝ)⁻¹) :
    Certified μ f b z d s := by
  have mint : Mint x.w y.w ⟨(f.child b).shape,s⟩ false n := by
    cases b <;> exact h.mint
  have plenty : y.w.Plenty n ⟨(f.child b).shape,s⟩ :=
    ⟨mint.hero,fun _ => Nat.cast_le.mpr mint.copies⟩
  have size : (f.src.size : ℝ) + 1 ≤ d := by
    have : (f.src.size : ℝ) ≤ P.s.M := by exact_mod_cast good.size
    linarith [P.s.M_add_one_le_T]
  have e := fines.trans (prec_high good.2)
  have nn := (f.K.shape.prod f.I.shape).vol_nonneg
  refine ⟨p.plenty plenty,h.err.trans fines,?_,?_,?_,?_⟩
  · rw [h.rate]
    rw [value_false,value_false] at delta
    have k := P.s.inv_F_le_T400
    rw [abs_le] at delta
    split <;> (rw [abs_le]; constructor <;> linarith [delta.1, delta.2])
  · rintro rfl
    refine le_trans (p.cold (A := Bundle.minusK (μ.portfolio f.input) (s.one _)) ?_ ?_) ?_
    · rw [Bundle.slots_minusK]; exact rich.prod plenty.rich
    · simpa only [Bundle.slots_minusK,Bundle.slots_minusI,Block.slots_map,Bundle.slots_eq,Mask.l_portfolio,Catalog.Fork.l_input,SlotList.size_prod,SlotList.size_map,SlotList.size_single,Stamp.l_one, Coupon.slots_saw, slots_blueprint, slots_printBlock,Nat.cast_add,Nat.cast_one] using size
    · refine (h.kernel rfl).trans ?_
      have := P.s.fee_small nn e
      linarith
  · rintro rfl
    refine le_trans (p.cold (A := Bundle.minusI (s.one _) (μ.portfolio f.input)) ?_ ?_) ?_
    · rw [Bundle.slots_minusI]; exact plenty.rich.prod rich
    · simpa only [Bundle.slots_minusK,Bundle.slots_minusI,Block.slots_map,Bundle.slots_eq,Mask.l_portfolio,Catalog.Fork.l_input,SlotList.size_prod,SlotList.size_map,SlotList.size_single,Stamp.l_one, Coupon.slots_saw, slots_blueprint, slots_printBlock,Nat.cast_add,Nat.cast_one] using le_trans (add_comm _ _).le size
    · refine (h.image rfl).trans ?_
      have := P.s.fee_small nn e
      linarith

  · rintro rfl
    refine le_trans (p.wire (rich.prod plenty.rich) ?_) ((h.wire rfl).trans ?_)
    · simpa only [Bundle.slots_minusK,Bundle.slots_minusI,Block.slots_map,Bundle.slots_eq,Mask.l_portfolio,Catalog.Fork.l_input,SlotList.size_prod,SlotList.size_map,SlotList.size_single,Stamp.l_one, Coupon.slots_saw, slots_blueprint, slots_printBlock,Nat.cast_add,Nat.cast_one] using size
    · have := P.s.fee_small nn e
      linarith

end Wallet.Production

theorem Ready.mint (r : Ready C μ x d)
    (h : Feed C f) (b : Bool) (sf : x.Safe)
    (u : ℕ) (big : P.s.T ≤ u)
    (le : u * (P.s.T : ℝ) ≤ d) (low : u * (P.s.T : ℝ) ≤ P.s.H)
    (calm : Calm μ x (u * (P.s.T : ℝ)) (printBlock f b)) :
    ∃ y, x.Below (u * (P.s.T : ℝ)) y ∧
      x.w.Preserves (2*u) y.w (2*u) ∧
      ∃ s, ∀ z : State W, y.w.Preserves (2*u) z.w u →
        |x.value μ (printBlock f false) - z.value μ (printBlock f false)| ≤
          (P.s.F : ℝ)⁻¹ →
        Certified μ f b z u s := by
  have e := r.batch_fines h b sf u big le low calm
  let A := blueprint (μ.portfolio f.input) b
  have rich (m) : x.w.Rich d (A.copies m).slots :=
    rich_pi fun _ => r.fork h
  have size (m) (hm : m ≤ 2*u+2) :
      ((A.copies m).slots.size : ℝ) ≤ u * (P.s.M : ℝ)^2 := by
    simp only [Block.slots_copies,SlotList.size_pi,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    have k := P.s.copies_size hm (show A.slots.size ≤ P.s.M from h.good.size)
      (P.s.T_pos_nat.trans_le big)
    push_cast
    exact k

  obtain ⟨w,s,good,prod⟩ := W.produce x.good (μ.portfolio f.input) b (2*u)
    (by have := P.s.T_pos_nat; omega) h.vol (r.fork h).hero
    ((rich _).has (by linarith [size _ le_rfl, P.s.uM2_le_uT u]))
  have bound := size (2*u) (by omega)
  have mv : x.w.Move (A.copies (2*u)).slots w := prod.move
  obtain ⟨y,rfl,walk⟩ := sf.walk good mv
    ((rich _).combine x.has x.owned.special (by linarith [P.s.uM2_le_uT u])).swap
    (by linarith [P.s.two_uM2 u])
  have p : x.w.Preserves (2*u) y.w (2*u) :=
    mv.preserves_rich walk.has.left (rich _) (by push_cast; linarith [P.s.two_u_add u])
  refine ⟨y,walk.below ((mul_le_mul_of_nonneg_right bound (by positivity)).trans (P.s.uM7 u)),p,s,?_⟩
  intro z p' delta
  refine prod.certify h.good e ?_ ?_ (Nat.cast_le.mpr big) delta
  · push_cast
    exact p.rich ((r.fork h).mono (by
      have := P.s.two_u_add u
      have : (0 : ℝ) ≤ u * (P.s.M : ℝ)^2 := by positivity
      linarith))
  · push_cast
    exact p'

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Round -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Tower

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ}

theorem round (t : Tower C μ x d)
    (s : Finset P.Task) (small : s.card ≤ P.s.T^4)
    (feed : ∀ q ∈ s, Feed C q.1)
    (pair : ∀ q ∈ s, (q.1,false) ∈ s)
    (low : x.pot + d ≤ (P.s.R : ℝ)^100)
    (u : ℕ) (big : P.s.T^300 ≤ u) (room : u * (P.s.F : ℝ)^5 ≤ d) :
    ∃ z, x.Below (d/2) z ∧
      ∀ q ∈ s, ∃ a, ∀ v, z.Below u v → Certified μ q.1 q.2 v u a := by
  classical
  obtain ⟨y,c,calm⟩ := t.stabilize (s.image fun q => printBlock q.1 q.2)
    (Finset.card_image_le.trans (small.trans (Nat.pow_le_pow_right P.s.T_pos_nat (by norm_num))))
    (by intro _ h; obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp h; exact (feed q m).probe _)
  let r := d / (P.s.F : ℝ)^3
  have score (q) (m : q ∈ s) : Calm μ y r (printBlock q.1 q.2) :=
    calm _ (Finset.mem_image_of_mem _ m)
  have cost_le (n : ℕ) (hn : n ≤ s.card) :
      n * (u * (P.s.T : ℝ)) ≤ r/2 := by
    unfold r
    exact P.s.cost_kit (hn.trans small) room

  have half : u * (P.s.T : ℝ) ≤ r/2 := by
    unfold r
    have := P.s.cost_kit (n := 1) (Nat.one_le_pow _ _ P.s.T_pos_nat) room
    rwa [Nat.cast_one, one_mul] at this
  have tiny : r ≤ d/8 := by unfold r; exact P.s.F3_div t.nn
  have uT0 : (0 : ℝ) ≤ u * (P.s.T : ℝ) := by positivity
  have loop (l : Finset P.Task) (sub : l ⊆ s) :
      ∃ z, y.Below (l.card * (u * (P.s.T : ℝ))) z ∧
        ∀ q ∈ l, ∃ a, ∀ v, y.Below r v → z.w.Preserves (2*u) v.w u →
          Certified μ q.1 q.2 v u a := by
    induction l using Finset.induction with
    | empty => exact ⟨y,y.below_refl.mono (by simp),by simp⟩
    | @insert q l hq ih =>
      obtain ⟨m,sub⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨z,b,saved⟩ := ih sub
      have mid := b.mono (cost_le _ (Finset.card_le_card sub))
      have below : x.Below d z := (c.trans mid).mono (by linarith [t.nn])
      obtain ⟨z',b',p,a,cert⟩ := (t.below below).mint
        (feed q m) q.2 (below.pot.trans low) u
        ((Nat.le_self_pow (by norm_num) _).trans big) (by linarith [t.nn])
        (by linarith [t.nn, x.nn, P.s.R100_le_H]) ((score q m).sub mid (by linarith))
      rw [Finset.card_insert_of_notMem hq]
      refine ⟨z',(b.trans b').mono (by push_cast; apply le_of_eq; ring),?_⟩
      intro q' h'
      rcases Finset.mem_insert.mp h' with h|h

      · subst q'
        refine ⟨a, fun v cv pv => cert v pv ?_⟩
        have calm₀ : Calm μ y r (printBlock q.1 false) := score _ (pair q m)
        have cz : y.Below r z := mid.mono (by linarith)
        have k1 := calm₀ cz cv
        have k2 := calm₀ cv cz
        rw [abs_le]; constructor <;> linarith
      · obtain ⟨a',old⟩ := saved q' h
        exact ⟨a',fun v cv pv => old v cv (p.trans pv)⟩
  obtain ⟨z,b,saved⟩ := loop s (by rfl)
  have mid := b.mono (cost_le _ le_rfl)
  refine ⟨z,(c.trans mid).mono (by linarith [t.nn]),?_⟩
  intro q h
  obtain ⟨a,cert⟩ := saved q h
  have uu : (u : ℝ) ≤ u * (P.s.T : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) P.s.T_one
  exact ⟨a,fun v cv => cert v ((mid.trans cv).mono (by linarith))
    (cv.gap.preserves (by push_cast; linarith))⟩

end Tower

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Layer -/
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

open scoped Classical

namespace Cabinet

def trim (C : P.Cabinet) (n : ℕ) : P.Cabinet where
  tokens := C.tokens.filter fun t => t.depth ≤ n
  size := (Finset.card_filter_le ..).trans C.size
  good h := C.good (Finset.mem_filter.mp h).1
  down {f _} h := by
    obtain ⟨h,d⟩ := Finset.mem_filter.mp h
    obtain ⟨sib,arg⟩ := C.down h
    exact ⟨fun b => Finset.mem_filter.mpr ⟨sib b,d⟩,
      fun i => Finset.mem_filter.mpr ⟨arg i,(f.arg_lt i).le.trans d⟩⟩

def tasks (C : P.Cabinet) : Finset P.Task :=
  (C.tokens.image Catalog.Tok.view).toRight

variable {C : P.Cabinet} {f : P.C.Fork} {n : ℕ}

theorem task_mem {b} : (f,b) ∈ C.tasks ↔ C.Knows f := by
  simp only [tasks, Finset.mem_toRight, Finset.mem_image]
  constructor
  · rintro ⟨t,h,e⟩
    have te : t = f.child b := Catalog.Tok.unroll.injective e
    exact knows_of (te ▸ h)
  · exact fun h => ⟨_,h.child b,rfl⟩

theorem task_card (C : P.Cabinet) : C.tasks.card ≤ P.s.T^3 :=
  Finset.card_toRight_le.trans (Finset.card_image_le.trans C.size)

theorem Knows.truncate (h : C.Knows f) (d : f.depth ≤ n) :
    (C.trim n).Knows f :=
  Finset.mem_filter.mpr ⟨h,d⟩

theorem Knows.feed (h : C.Knows f) (d : f.depth ≤ n+1) :
    Feed (C.trim n) f := by
  have slots : f.src.All (· ∈ (C.trim n).tokens) :=
    fun i => Finset.mem_filter.mpr ⟨h.src i,Nat.le_of_lt_succ ((f.arg_lt i).trans_le d)⟩
  exact ⟨h.good,fits_of_lot slots⟩

def Height (C : P.Cabinet) (n : ℕ) : Prop :=
  ∀ ⦃t⦄, t ∈ C.tokens → t.depth ≤ n

theorem height_J (C : P.Cabinet) : C.Height P.s.J := fun _ h => (C.good h).2

theorem height_trim (C : P.Cabinet) (n : ℕ) : (C.trim n).Height n :=
  fun _ h => (Finset.mem_filter.mp h).2

end Cabinet

namespace Mask

def fromTask (g : P.Task → P.Stamp) : P.Mask where
  tag t := t.view.elim P.tag g
  seed _ := rfl

def basic (P : Palette) : P.Mask :=
  fromTask fun _ => ⟨0,none,false,0,0,le_rfl⟩

theorem portfolio_congr {α : Shape P.g} (x : Bundle P.C.tokens α) {μ ν : P.Mask}
    (h : x.l.All fun t => μ.tag t = ν.tag t) : μ.portfolio x = ν.portfolio x := by
  let pack (s : x.l.I → P.Stamp) : Bundle P.W α :=
    ⟨.ofFamily (fun i => ⟨(x.l.slot i).shape,s i⟩), x.coords⟩
  exact congrArg pack (show (fun i => μ.tag (x.l.slot i)) =
    (fun i => ν.tag (x.l.slot i)) from funext h)

def splice (μ ν : P.Mask) (n : ℕ) : P.Mask where
  tag t := if t.depth ≤ n then μ.tag t else ν.tag t
  seed k := by simp [μ.seed]

theorem splice_input (μ ν : P.Mask) {n : ℕ} {f : P.C.Fork} (d : f.depth ≤ n+1) :
    (μ.splice ν n).portfolio f.input = μ.portfolio f.input :=
  portfolio_congr _ fun i => ite_eq_left (Nat.le_of_lt_succ ((f.arg_lt i).trans_le d))

end Mask

namespace Ready

variable {C : P.Cabinet} {μ ν : P.Mask} {x : State W} {d : ℝ}

theorem cert (r : Ready C μ x d) {f} (h : C.Knows f) (b) :
    Certified μ f b x d (μ.tag (f.child b)) :=
  ⟨r.plenty (.inl (h.child b)),r.sharp (.inl (h.child b)),r.witness h b⟩

theorem of_cert (deep : (P.s.T : ℝ)^300 ≤ d)
    (h : ∀ f, C.Knows f → ∀ b, Certified μ f b x d (μ.tag (f.child b))) :
    Ready C μ x d where
  deep := deep
  plenty {t} vt := by
    induction t using Catalog.Tok.induction with
    | seed k => exact plenty_native _ _ (μ.seed_native k)
    | child f b _ => exact (h f vt.knows b).plenty

  sharp {t} vt := by
    induction t using Catalog.Tok.induction with
    | seed k =>
      rw [μ.seed]
      exact le_trans (show P.s.dust ≤ _ from P.s.dust_le_inv_F) (P.prec_low _)
    | child f b _ => exact (h f vt.knows b).sharp
  witness hf b := (h _ hf b).witness

theorem splice {n : ℕ} (r : Ready (C.trim n) μ x d) (height : C.Height (n+1))
    (made : ∀ f, C.Knows f → ∀ b, Certified μ f b x d (ν.tag (f.child b))) :
    Ready C (μ.splice ν n) x d := by
  refine of_cert r.deep (fun f hf b => ?_)
  have ht : f.depth ≤ n+1 := height hf
  have c : Certified μ f b x d ((μ.splice ν n).tag (f.child b)) := by
    simp only [Mask.splice,Catalog.Fork.depth_child]
    by_cases hd : f.depth ≤ n
    · simp only [hd, ↓reduceIte]; exact r.cert (hf.truncate hd) b
    · simp only [hd, ↓reduceIte]; exact made f hf b
  exact ⟨c.plenty,c.sharp, by rw [μ.splice_input ν ht]; exact c.witness⟩

end Ready

namespace Tower

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ} {n : ℕ}

set_option maxRecDepth 4096 in
theorem zero (h : C.Height 0) (x : State W) (deep : (P.s.T : ℝ)^300 ≤ d) :
    Tower C (.basic _) x d where
  nn := (P.s.T_pow_pos 300).le.trans deep
  below _ := Ready.of_cert deep (fun f hf => by
    have a : f.depth ≤ 0 := h hf
    unfold Catalog.Fork.depth at a
    omega)

theorem layer (t : Tower (C.trim n) μ x d) (height : C.Height (n+1))
    (low : x.pot + d ≤ (P.s.R : ℝ)^100)
    (u : ℕ) (big : P.s.T^300 ≤ u) (room : u * (P.s.F : ℝ)^5 ≤ d) :
    ∃ z, x.Below (d/2) z ∧ ∃ ν, Tower C ν z u := by
  have feed (q) (m : q ∈ C.tasks) : Feed (C.trim n) q.1 := by
    have hf := Cabinet.task_mem.mp m
    exact hf.feed (height hf)
  obtain ⟨z,b,made⟩ := t.round C.tasks (C.task_card.trans (Nat.pow_le_pow_right P.s.T_pos_nat (by norm_num))) feed
    (fun _ m => Cabinet.task_mem.mpr (Cabinet.task_mem.mp m)) low u big room
  let g (q : P.Task) : P.Stamp :=
    if h : q ∈ C.tasks then (made q h).choose else μ.tag (q.1.child q.2)
  refine ⟨z,b,μ.splice (.fromTask g) n,Nat.cast_nonneg _,?_⟩
  intro v cv

  have k := P.s.u_two_le room
  have U0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have r := (t.below ((b.trans cv).mono (by linarith))).mono
    (show _ ≤ (u : ℝ) by exact_mod_cast big) (by linarith)
  refine r.splice height (fun f hf i => ?_)
  have m := (Cabinet.task_mem (b := i)).mpr hf
  change Certified μ f i v u (g (f,i))
  simpa only [g,dite_eq_left m] using (made (f,i) m).choose_spec v cv

end Tower

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.ClaimBatch -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Wallet

def bid (w : P.Wallet) (d : Coupon P.C P.roll) (x : Bundle P.W d.src) : ℝ :=
  (P.s.L * (wr x - we x) - 2 * P.s.L * d.ask P.supply w.q x -
    d.S - P.s.fee d.src.vol) / (1 + P.s.disc)

end Wallet

namespace Bill

variable {ι : Type} [Fintype ι] (d : ι → Coupon P.C P.roll)
variable (accept : ∀ i, P.accept (d i)) (x : ∀ i, Bundle P.W (d i).src)

abbrev batch (d : ι → Coupon P.C P.roll)
    (accept : ∀ i, P.accept (d i)) (x : ∀ i, Bundle P.W (d i).src) : P.Bill where
  coupons := .ofFamily d
  accept := accept
  target := .pi x

theorem coupons_batch : (batch d accept x).coupons = .ofFamily d := rfl

theorem target_batch :
    (batch d accept x).target.l = .pi (fun i => (x i).l) := rfl

theorem bid_batch {w : P.Wallet} (hw : Sound E w) (h : w.Has (Bundle.pi x).slots) :
    ∑ i, w.bid (d i) (x i) ≤ (batch d accept x).claim w := by
  simp only [bid, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

  rw [← wr_pi, ← we_pi]
  unfold claim
  change
    (_ - 2 * P.s.L * (∑ i, (d i).ask P.supply w.q (x i)) - _ - _) / _ ≤
    (P.s.L * (wr (.pi x) - we (.pi x)) -
      2 * P.s.L * (Coupon.pi d).ask P.supply w.q (.pi x) -
      (∑ i, (d i).S) - (∑ i, P.s.fee (d i).src.vol)) / _
  have k := mul_le_mul_of_nonneg_left (hw.ask_pi d x h)
    (show (0 : ℝ) ≤ 2 * P.s.L by linarith [P.s.L_pos])
  refine div_le_div_of_nonneg_right ?_ (by linarith [P.s.disc_nn])
  linarith

def void (P : Palette) : P.Bill :=
  batch (fun i : Empty => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)

theorem void_owned : (void P).Owned := by
  simp only [Owned,void,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi,OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx,OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil,OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop,OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk,OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod,OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,OAI.NumberTheory.EllipticRank.Gems.Block.slots_map,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn,OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj,OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read,OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap,OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input,OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key,OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux,OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux,OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key,OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse,OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single,OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.coupons_batch,OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.target_batch]
  intro i; first | exact i.elim | exact i.1.elim | (obtain ⟨e, _⟩ := i; exact e.elim)

theorem void_length : (void P).coupons.size = 0 := Fintype.card_empty

theorem void_has (w : P.Wallet) : w.Has (void P).target.slots := by
  apply has_native
  simp only [void,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map,OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag,OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi,OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod,OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi,OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx,OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil,OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop,OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk,OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod,OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,OAI.NumberTheory.EllipticRank.Gems.Block.slots_map,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn,OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj,OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read,OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap,OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input,OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key,OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux,OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux,OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key,OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux,OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed,OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse,OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil,OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single,OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.coupons_batch,OAI.NumberTheory.EllipticRank.Inv.Palette.Bill.target_batch]
  intro i; first | exact i.elim | exact i.1.elim | (obtain ⟨e, _⟩ := i; exact e.elim)

theorem void_claim {w : P.Wallet} (hw : Sound E w) : 0 ≤ (void P).claim w := by
  refine le_trans ?_ (bid_batch _ _ _ hw (void_has w))
  simp

end Bill

theorem Bank.begin (W : Bank E) : ∃ x : State W, x.pot ≤ 0 := by
  obtain ⟨w,good,ink,spent⟩ := W.start
  let x : State W := ⟨w,good,by rw [ink]; exact P.s.H_pos.le,.void _,
    by rw [Bill.void_length (P := P), Nat.cast_zero]; exact P.s.H_pos.le,
    Bill.void_owned,Bill.void_has w⟩

  refine ⟨x,?_⟩
  simp only [State.pot,x,spent,ink,Bill.void_length]
  have := Bill.void_claim (W.sound good)
  first | linarith | (norm_num; linarith) | (simp; linarith)

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock.Tower -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bank

theorem build_aux (W : Bank E) (n : ℕ) (C : P.Cabinet) (height : C.Height n)
    (u : ℕ) (big : P.s.T^300 ≤ u)
    (low : u * (P.s.F^5)^n ≤ P.s.R^20) :
    ∃ μ, ∃ x : State W, Tower C μ x u ∧ x.pot + u ≤ (P.s.R : ℝ)^20 := by
  induction n generalizing u C with
  | zero =>
    obtain ⟨x,h⟩ := W.begin
    rw [pow_zero, mul_one] at low
    have k : (u : ℝ) ≤ (P.s.R : ℝ)^20 := by exact_mod_cast low
    exact ⟨_,x,Tower.zero height x (by exact_mod_cast big),by linarith⟩
  | succ n ih =>
    rw [pow_succ' _ n, ← mul_assoc] at low
    obtain ⟨μ,x,t,p⟩ := ih (C.trim n) (C.height_trim n) (u * P.s.F^5)
      (big.trans (Nat.le_mul_of_pos_right _ (pow_pos P.s.F_pos_nat 5))) low
    have r20 : (P.s.R : ℝ)^20 ≤ (P.s.R : ℝ)^100 := pow_le_pow_right₀ P.s.R_one (by norm_num)
    have room : (u : ℝ) * (P.s.F : ℝ)^5 ≤ ((u * P.s.F^5 : ℕ) : ℝ) := by push_cast; exact le_rfl
    obtain ⟨z,b,ν,t'⟩ := t.layer height (by linarith) u big room
    have k := P.s.u_two_le room
    exact ⟨ν,z,t',by linarith [b.pot]⟩

theorem build (W : Bank E) (C : P.Cabinet) :
    ∃ μ, ∃ x : State W, Tower C μ x ((P.s.F : ℝ)^5) ∧ x.pot ≤ (P.s.R : ℝ)^20 := by
  have e : (P.s.F^5)^P.s.J = P.s.R^5 := by
    rw [← pow_mul,mul_comm, pow_mul]
    rfl

  obtain ⟨μ,x,t,p⟩ := W.build_aux _ C C.height_J (P.s.F^5) P.s.T300_le_F5_nat (by rw [e]; exact P.s.F5R5_nat)
  rw [Nat.cast_pow] at t
  exact ⟨μ,x,t,by linarith [p, (Nat.cast_nonneg (α := ℝ) (P.s.F^5))]⟩

set_option maxRecDepth 4096 in
theorem stabilize (W : Bank E) (C : P.Cabinet) (scores : Finset P.QueryBlock)
    (card : scores.card ≤ P.s.T^10) (probe : ∀ A ∈ scores, C.Probe A) :
    ∃ μ, ∃ x : State W, Tower C μ x ((P.s.T : ℝ)^300) ∧
      x.pot ≤ (P.s.R : ℝ)^30 ∧
      (∀ A ∈ scores, Calm μ x ((P.s.T : ℝ)^300) A) ∧
      ∀ z : State W, x.w.Gap 0 z.w → x.pot ≤ z.pot + 1 := by
  obtain ⟨μ,u,t,p⟩ := W.build C
  obtain ⟨v,b,c⟩ := t.stabilize scores card probe
  obtain ⟨x,h,m⟩ := v.mini
  exact ⟨μ,x,
    ⟨(P.s.T_pow_pos 300).le,fun g => (t.below (((b.trans h).trans g).mono P.s.F5_room)).mono
      le_rfl P.s.T300_le_F5⟩,
    by linarith [p, b.pot, h.pot, P.s.R20_F5], fun A a => (c A a).sub h P.s.T300_le_F5_div_F3, m⟩

end Bank

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Lock -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

theorem Bank.seal (W : Bank E) (B : P.Book) : Nonempty (Seal W B) := by
  obtain ⟨μ,x,t,l,c,m⟩ := W.stabilize B.toCabinet (B.atoms none)
    ((B.atoms_card none).trans P.s.M3_le_T10_nat) (fun _ => B.atom)
  exact ⟨⟨μ,x,t,l,c _,m _⟩⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
