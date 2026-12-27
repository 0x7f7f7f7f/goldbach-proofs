import Conjectures.Bsd.ClosureDotPort02.SPDBinary
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Tally_Finset
import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part11
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.Data.Fintype.BigOperators

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

-- OAI.NumberTheory.RankCircuits.NSA.Fresh
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel

open Filter

structure Source (K : Type) where
  Coord : Type
  [order : LinearOrder Coord]
  [nonempty : Nonempty Coord]
  after (f : K → Coord) : ∃ i, ∀ k, f k < i
  uf : Ultrafilter (Coord → Finset K)
  fresh (i : Coord) (p : Finset K → (Coord → Finset K) → Prop)
    (hp : ∀ a x y, (∀ j < i, x j = y j) → (p a x ↔ p a y))
    (s : Finset K)
    (win : ∀ a ≥ s, ∀ᶠ x in uf, p a x) : ∀ᶠ x in uf, p (x i) x

namespace Fresh

variable {K C : Type} [LinearOrder C] [WellFoundedLT C]

abbrev U (C K : Type) := Ultrafilter (C → Finset K)

open Classical

omit [WellFoundedLT C] in
def addCoord (i : C) (u : U C K) : U C K :=
  (Ultrafilter.of (atTop : Filter (Finset K))).bind fun a =>
    u.map fun x => Function.update x i a

def combine {I : Type} [LinearOrder I] (f : I → U C K) : U C K :=
  if _h : Nonempty I then (Ultrafilter.of atTop).bind f else (pure (fun _ => ∅) : Ultrafilter _)

def before (j : C) : U C K :=
  WellFounded.fix wellFounded_lt (C := fun _ => U C K) (fun j prev =>
    combine (fun i : {i // i < j} => addCoord i.1 (prev i.1 i.2))) j

def through (i : C) : U C K := addCoord i (before i)

omit [LinearOrder C] [WellFoundedLT C] in
theorem combine_ok {I : Type} [LinearOrder I] (p : (C → Finset K) → Prop)
    (f : I → U C K) (g : U C K) (i : I)
    (h : ∀ j ≥ i, (∀ᶠ x in f j, p x) ↔ (∀ᶠ x in g, p x)) :
    (∀ᶠ x in combine f, p x) ↔ (∀ᶠ x in g, p x) := by
  have : Nonempty I := ⟨i⟩
  rw [combine, dite_eq_left this]
  change (∀ᶠ j in Ultrafilter.of (atTop (α := I)), ∀ᶠ x in f j, p x) ↔ _
  rw [eventually_congr (eventually_atTop.mpr ⟨i,h⟩ |>.filter_mono (Ultrafilter.of_le _)), eventually_const]

theorem before_eq (j : C) : (before j : U C K) = combine (fun i : {i // i < j} => through i.1) :=
  WellFounded.fix_eq ..

theorem through_same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k < i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (through i : U C K), p x) ↔ (∀ᶠ x in (before i : U C K), p x) := by
  change (∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
    ∀ᶠ x in (before i : U C K), p (Function.update x i a)) ↔ _
  simp only [show ∀ x a, p (Function.update x i a) ↔ p x from
    fun _ _ => hp _ _ fun _ h => Function.update_of_ne h.ne _ _, eventually_const]

theorem same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k ≤ i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (combine through : U C K), p x) ↔ (∀ᶠ x in (through i : U C K), p x) := by
  apply combine_ok _ _ _ i
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro h
    rcases h.eq_or_lt with rfl | h
    · rfl
    rw [through_same _ _ (fun x y e => hp x y fun _ g => e _ (g.trans_lt h)), before_eq]
    exact combine_ok _ _ _ ⟨i,h⟩ fun k => ih k k.2

def source [Nonempty C] (after : ∀ f : K → C, ∃ i, ∀ k, f k < i) : Source K where
  Coord := C
  after := after
  uf := combine through
  fresh i p hp s win := by
    apply (same i _ (fun x y e => by
      rw [e i le_rfl]
      exact hp _ x y (fun j h => e j h.le))).mpr
    change ∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
      ∀ᶠ x in (before i : U C K), p (Function.update x i a i) (Function.update x i a)
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    refine eventually_atTop.mpr ⟨s,fun a g => ?_⟩
    specialize win a g
    rw [same i _ (fun x y e => hp _ x y (fun j h => e j h.le)), through_same _ _ (hp _)] at win
    simpa only [Function.update_self] using win.mono (fun x hx =>
      (hp a (Function.update x i a) x (fun j h => Function.update_of_ne h.ne ..)).mpr hx)

end Fresh

open Cardinal

theorem Source.exists (K : Type) [Infinite K] : Nonempty (Source K) := by
  let C := ((2 : Cardinal) ^ #K).ord.ToType
  have h : #K < Order.cof C := by
    rw [Ordinal.cof_toType]
    exact Cardinal.lt_cof_ord_power (aleph0_le_mk K) one_lt_two
  have : Nonempty C := not_isEmpty_iff.mp
    (mt Order.cof_eq_zero_iff.mpr (ne_of_gt (bot_le.trans_lt h)))
  refine ⟨Fresh.source (C := C) fun f => ?_⟩
  by_contra! e
  exact h.not_ge ((Order.cof_le (s := Set.range f) fun i => by
    obtain ⟨k,hk⟩ := e i; exact ⟨_,⟨k,rfl⟩,hk⟩).trans mk_range_le)

instance Source.coordOrder {K : Type} (s : Source K) : LinearOrder s.Coord := s.order
instance Source.coordNonempty {K : Type} (s : Source K) : Nonempty s.Coord := s.nonempty

end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
end

-- OAI.NumberTheory.RankCircuits.NSA.RootCount
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

def horizonCount (n : ℕ) : ℕ :=
  let d : ℕ := 2 ^ (2 ^ (n ^ (510000000 + 1)))
  ⌈Real.exp (Real.exp ((57/100000) * Real.log d))⌉₊

theorem horizonCount_pos (n : ℕ) : 0 < horizonCount n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

namespace ShelfModel

def rootCount (n : ℕ) :=
  Nat.findGreatest (fun d => d ^ (n+1) ≤ max n (horizonCount n)) (max n (horizonCount n))

theorem le_rootCount {n d : ℕ} (h : d ^ (n+1) ≤ max n (horizonCount n)) :
    d ≤ rootCount n := by
  have : d ≤ d ^ (n+1) := Nat.le_self_pow (by omega) _
  exact Nat.le_findGreatest (this.trans h) h

theorem rootCount_pos (n : ℕ) : 0 < rootCount n := le_rootCount (d := 1) (by
  rw [one_pow]
  exact le_trans (horizonCount_pos _) (le_max_right ..))

theorem root_pow (n : ℕ) : rootCount n ^ (n+1) ≤ max n (horizonCount n) :=
  Nat.findGreatest_spec (P := fun d => d^(n+1) ≤ max n (horizonCount n)) (Nat.zero_le _) (by simp)

end ShelfModel
end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.NSA.Shelf
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel
open Filter

def Alphabet : ℕ → Type
  | 0 => ℕ
  | n+1 => Set (Alphabet n)

def Letter := Σ n, Alphabet n

abbrev Scroll := List Letter

namespace Plane

structure Sample where
  outer : ℕ
  budget : ℕ
  idx : ℕ
  tape : List (List Scroll)

def Stage := ℕ → ℕ

def Stage.at (s : Stage) : ℕ → ℕ := s

def trim (s : Stage) (i : Sample) : Sample :=
  { i with tape := i.tape.take (s.at i.outer) }

theorem trim_trim {s t : Stage} {i : Sample} (h : s.at i.outer ≤ t.at i.outer) :
    trim s (trim t i) = trim s i := by
  simp only [trim, List.take_take, min_eq_left h]

theorem trim_prefix (s : Stage) (i : Sample) :
    (trim s i).tape.flatten <+: i.tape.flatten :=
  (List.take_prefix _ _).flatten

def tapeAux (a b c : ℕ) (l : List (Sample → Scroll)) : ℕ → List (List Scroll)
  | 0 => []
  | n+1 =>
    let t := tapeAux a b c l n
    t ++ [l.map fun f => f ⟨a,b,c,t⟩]

private theorem tapeAux_length {a b c l} (n : ℕ) :
    (tapeAux a b c l n).length = n := by
  induction n <;> simp [tapeAux, *]

private theorem tapeAux_flat {a b c l} (n : ℕ) :
    (tapeAux a b c l n).flatten.length = n * l.length := by
  induction n with
  | zero => simp [tapeAux]
  | succ n ih =>
    simp only [tapeAux, List.flatten_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem tapeAux_take {a b c l} {n m : ℕ} (h : m ≤ n) :
    (tapeAux a b c l n).take m = tapeAux a b c l m := by
  induction n, h using Nat.le_induction with
  | base => simp [List.take_of_length_le, tapeAux_length]
  | succ n h ih =>
    rw [tapeAux, List.take_append_of_le_length (by simpa [tapeAux_length]), ih]

abbrev Input := ℕ × (ℕ → ℕ) × Finset (Sample → Scroll) × (ℕ → ℕ)

def sample (x : Input) : Sample :=
  let a := x.1
  let n := x.2.1 a
  let l := x.2.2.1.toList
  let b := max n (n * l.length)
  let c := x.2.2.2 b
  ⟨a,b,c,tapeAux a b c l n⟩

def uf : Ultrafilter Sample := by
  classical
  exact Ultrafilter.map sample (Ultrafilter.of atTop)

abbrev full : Filter Sample := ↑uf

private theorem often {P : Sample → Prop} (y : Input)
    (h : ∀ x, y ≤ x → P (sample x)) : ∀ᶠ i in full, P i := by
  classical
  exact ((eventually_ge_atTop y).mono h).filter_mono (Ultrafilter.of_le _)

theorem outer_ge (n : ℕ) : ∀ᶠ i in full, n ≤ i.outer :=
  often (n,id,∅,id) fun _ h => h.1

theorem budget_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.outer ≤ i.budget :=
  often (0,f,∅,id) fun _ h => le_trans (h.2.1 _) (le_max_left ..)

theorem idx_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.budget ≤ i.idx :=
  often (0,id,∅,f) fun _ h => h.2.2.2 _

theorem short : ∀ᶠ i in full, i.tape.flatten.length ≤ i.budget :=
  often (0,id,∅,id) fun _ _ => by
    simp only [sample, tapeAux_flat]
    exact le_max_right ..

def Stage.next (s : Stage) : Stage := fun n => s.at n + 1

theorem capture (s : Stage) (f : Sample → Scroll) :
    ∀ᶠ i in full, f (trim s i) ∈ (trim s.next i).tape.flatten := by
  refine often (0,s.next.at,{f},id) fun x h => ?_
  have hm : s.at x.1 + 1 ≤ x.2.1 x.1 := h.2.1 x.1
  have hf : f ∈ x.2.2.1.toList :=
    Finset.mem_toList.mpr (h.2.2.1 (Finset.mem_singleton_self _))
  have nx : s.next.at x.1 = s.at x.1 + 1 := rfl
  simp only [sample, trim, nx, tapeAux_take hm, tapeAux_take (Nat.le_of_succ_le hm)]
  rw [tapeAux, List.flatten_append, List.flatten_singleton]
  exact List.mem_append_right _ (List.mem_map_of_mem hf)

instance : Preorder Stage where
  le s t := ∀ᶠ i in full, s.at i.outer ≤ t.at i.outer
  le_refl _ := Filter.Eventually.of_forall fun _ => le_rfl
  le_trans := by
    intro s t u h g
    exact (h.and g).mono fun _ ⟨a,b⟩ => le_trans a b

namespace Stage

theorem le_iff {s t : Stage} :
    s ≤ t ↔ ∀ᶠ i in full, s.at i.outer ≤ t.at i.outer := Iff.rfl

theorem total (s t : Stage) : s ≤ t ∨ t ≤ s :=
  Ultrafilter.eventually_or.mp (Filter.Eventually.of_forall fun _ => le_total _ _)

theorem le_next (s : Stage) : s ≤ s.next :=
  Filter.Eventually.of_forall fun _ => Nat.le_succ _

def first : Stage := fun _ => 0

theorem first_le (s : Stage) : first ≤ s :=
  Filter.Eventually.of_forall fun _ => Nat.zero_le _

def joint (s t : Stage) : Stage := fun n => max (s.at n) (t.at n)

theorem le_joint_left (s t : Stage) : s ≤ s.joint t :=
  Filter.Eventually.of_forall fun _ => le_max_left ..

theorem le_joint_right (s t : Stage) : t ≤ s.joint t :=
  Filter.Eventually.of_forall fun _ => le_max_right ..

theorem sequence_bound (s : ℕ → Stage) : ∃ t, ∀ m, s m ≤ t := by
  refine ⟨fun n => (Finset.range (n+1)).sup fun m => (s m).at n, fun m => ?_⟩
  exact (outer_ge m).mono fun i h => Finset.le_sup (f := fun m => (s m).at i.outer)
     (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

end Stage
end Plane
end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
end

-- OAI.NumberTheory.RankCircuits.NSA.Hull
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel

open Filter

abbrev Requests := ℕ → ℕ

def source : Source Requests := Classical.choice (Source.exists Requests)

abbrev Coor := source.Coord
abbrev Outer := Coor → Finset Requests

structure World where
  head : Plane.Sample
  outer : Outer

def World.idx (w : World) := w.head.idx

def uf : Ultrafilter World := source.uf.bind fun out => Plane.uf.map fun head => ⟨head, out⟩
abbrev full : Filter World := ↑uf

theorem plane {p : Plane.Sample → Prop} (h : ∀ᶠ i in Plane.full, p i) :
    ∀ᶠ w in full, p w.head :=
  show ∀ᶠ _ in (source.uf : Filter Outer), ∀ᶠ i in Plane.full, p i from eventually_const.mpr h

theorem idx_ge (f : ℕ → ℕ) : ∀ᶠ w in full, f w.head.budget ≤ w.idx :=
  plane (Plane.idx_ge f)

structure Sample where
  head : Plane.Sample
  z : ℕ

def Sample.idx (s : Sample) := s.head.idx

structure Stage where
  horizon : Plane.Stage
  z : World → ℕ
  coord : Coor
  exponent : ℕ → ℕ
  size (w : World) : z w < rootCount w.idx ^ exponent w.head.outer
  depends (s : Plane.Sample) (a b : Outer) : (∀ i ≤ coord, a i = b i) → z ⟨s,a⟩ = z ⟨s,b⟩

def trim (j : Stage) (w : World) : Sample :=
  ⟨Plane.trim j.horizon w.head, j.z w⟩

theorem trim_congr (j : Stage) (s) (a b : Outer) (e : ∀ i ≤ j.coord, a i = b i) :
    trim j ⟨s,a⟩ = trim j ⟨s,b⟩ := by unfold trim; rw [j.depends s a b e]

namespace Stage

instance : Preorder Stage where
  le i j := ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i
  le_refl _ := ⟨id, .rfl⟩
  le_trans i j k h g := by
    obtain ⟨r,e⟩ := h
    obtain ⟨s,d⟩ := g
    exact ⟨r ∘ s, (e.and d).mono fun _ p => (congrArg r p.2).trans p.1⟩

theorem le_iff {i j : Stage} : i ≤ j ↔ ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i := Iff.rfl

def bare (s : Plane.Stage) : Stage :=
  ⟨s, fun _ => 0, Classical.ofNonempty, fun _ => 0, by simp, by simp⟩

def first := bare .first

theorem small (j : Stage) :
    ∀ᶠ w in full, j.z w < max w.idx (horizonCount w.idx) := by
  filter_upwards [plane (Plane.budget_ge j.exponent), idx_ge id] with w h k
  exact (j.size w).trans_le ((Nat.pow_le_pow_right (rootCount_pos _) (h.trans (k.trans
    (Nat.le_succ _)))).trans (root_pow _))

private theorem coding (m b : ℕ) (e : Fin m → ℕ) :
    ∃ (enc : (Fin m → ℕ) → ℕ) (dec : ℕ → ℕ → ℕ), ∀ a, (∀ i, a i < b^(e i)) →
      enc a < b^(∑ i, e i) ∧ ∀ i : Fin m, dec (enc a) i.val = a i := by
  classical
  have : Fintype.card (∀ i, Fin (b^(e i))) = b^(∑ i, e i) := by
    simp [Finset.prod_pow_eq_pow_sum]
  let f := Fintype.equivFinOfCardEq this
  refine ⟨fun a => if h : ∀ i, a i < _ then (f fun i => ⟨_, h i⟩).val else 0,
    fun z i => if h : z < _ ∧ i < m then (f.symm ⟨z,h.1⟩ ⟨i,h.2⟩).val else 0, ?_⟩
  intro a h; simp [h]

theorem sequence_bound (js : ℕ → Stage) : ∃ t, ∀ n, js n ≤ t := by
  obtain ⟨s,hs⟩ := Plane.Stage.sequence_bound fun n => (js n).horizon
  obtain ⟨c,hc⟩ := source.after fun f => (js (f 0)).coord
  let e (m : ℕ) (i : Fin m) := (js i.val).exponent m
  choose enc dec spec using fun m n => coding m (rootCount n) (e m)
  let zs (w : World) (i : Fin w.head.outer) := (js i.val).z w
  have good (w : World) (i) : zs w i < rootCount w.idx ^ e w.head.outer i := Stage.size ..
  let t : Stage := {
    horizon := s
    coord := c
    exponent := fun m => ∑ i, e m i
    z := fun w => enc _ w.idx (zs w)
    size := fun w => (spec _ _ _ (good w)).1
    depends := fun s a b h => congrArg _ (funext fun i =>
      (js i.val).depends _ a b fun _ g => h _ (g.trans (hc fun _ => i.val).le)) }
  refine ⟨t, fun n => ⟨fun x => ⟨Plane.trim (js n).horizon x.head,
    dec x.head.outer x.idx x.z n⟩, ?_⟩⟩
  filter_upwards [plane (Plane.Stage.le_iff.mp (hs n)), plane (Plane.outer_ge (n+1))] with w h k
  exact congrArg₂ Sample.mk (Plane.trim_trim h)
    ((spec _ _ _ (good w)).2 ⟨n,k⟩)

theorem joint_exists (s t : Stage) : ∃ u, s ≤ u ∧ t ≤ u :=
  let ⟨_,h⟩ := sequence_bound fun | 0 => s | _ => t
  ⟨_,h 0,h 1⟩

def joint (s t : Stage) := (joint_exists s t).choose

theorem le_joint_left (s t : Stage) : s ≤ s.joint t :=
  (joint_exists s t).choose_spec.1

theorem le_joint_right (s t : Stage) : t ≤ s.joint t :=
  (joint_exists s t).choose_spec.2

end Stage
end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
end

-- OAI.NumberTheory.RankCircuits.NSA.Boot
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open ShelfModel

variable {j : Stage}

abbrev base (j : Stage) : Filter Sample := ↑(uf.map (trim j))

structure Reidx (j : Stage) where
  stage : Stage
  run : Sample → Sample
  le : j ≤ stage
  eqv : (run ∘ trim stage) =ᶠ[full] trim j

instance : CoeFun (Reidx j) (fun _ => Sample → Sample) := ⟨Reidx.run⟩

def Reidx.grow {k : Stage} (h : j ≤ k) : Reidx j :=
  ⟨k, (Stage.le_iff.mp h).choose, h, (Stage.le_iff.mp h).choose_spec⟩

def Reidx.comp (p : Reidx j) (q : Reidx p.stage) : Reidx j :=
  ⟨q.stage, fun i => p (q i), p.le.trans q.le,
   (p.eqv.and q.eqv).mono fun _ h => (congrArg p h.2).trans h.1⟩

theorem reindex_of_eventually {p : Sample → Prop} (h : ∀ᶠ i in base j, p i) :
    ∃ r : Reidx j, r.stage = j ∧ ∀ i, p (r i) := by
  classical
  obtain ⟨k,hk⟩ := h.exists
  change ∀ᶠ i in full, p (trim j i) at h
  refine ⟨⟨j, fun i => if p i then i else k, le_rfl,
    h.mono fun _ hi => ite_eq_left hi⟩, rfl, fun i => ?_⟩
  change p (if p i then i else k)
  split <;> assumption

namespace GermKit

def G (α : Type u) :=
  {d : Germ full α // ∃ (j : Stage) (x : Sample → α), (↑(x ∘ trim j) : Germ full α) = d}

def g (j : Stage) {α : Type u} (x : Sample → α) : G α :=
  ⟨↑(x ∘ trim j), j, x, rfl⟩

theorem geq {α : Type u} {x y : Sample → α} :
    g j x = g j y ↔ x =ᶠ[base j] y :=
  Subtype.val_injective.eq_iff.symm.trans Germ.coe_eq

theorem g_surj (α : Type u) (d : G α) : ∃ j x, g j x = d :=
  let ⟨_,_,h⟩ := d.property
  ⟨_,_,Subtype.ext h⟩

theorem g_reidx {α : Type u} (r : Reidx j) (x : Sample → α) :
    g r.stage (fun i => x (r i)) = g j x :=
  Subtype.ext (Germ.coe_eq.mpr (r.eqv.mono fun _ => congrArg x))

def support {α : Type u} (d : G α) := (g_surj _ d).choose

theorem support_le {α : Type u} {d : G α} (h : support d ≤ j) :
    ∃ x, g j x = d :=
  let ⟨x,e⟩ := (g_surj _ d).choose_spec
  ⟨_,(g_reidx (.grow h) x).trans e⟩

theorem pair_surj {α : Type u} {β : Type v} (a : G α) (b : G β) :
    ∃ j x y, g j x = a ∧ g j y = b :=
  let ⟨_,h⟩ := support_le (Stage.le_joint_left (support a) (support b))
  let ⟨_,h'⟩ := support_le (Stage.le_joint_right (support a) (support b))
  ⟨_,_,_,h,h'⟩

def G.map {α : Type u} {β : Type v} (f : α → β) (a : G α) : G β :=
  ⟨Germ.map f a.1, by obtain ⟨k,x,rfl⟩ := g_surj _ a; exact ⟨k,f ∘ x,rfl⟩⟩

def G.map₂ {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    (a : G α) (b : G β) : G γ :=
  ⟨Germ.map₂ f a.1 b.1, by
    obtain ⟨k,x,y,rfl,rfl⟩ := pair_surj a b
    exact ⟨k,fun i => f (x i) (y i),rfl⟩⟩

structure D where
  type : Type u
  val : type

theorem dyn_inj {α : Type u} : Function.Injective (D.mk α) :=
  fun _ _ h => eq_of_heq (D.mk.inj h).2

def tok (d : G D) : G (Type u) := G.map D.type d

def pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) : G D := g j fun i => ⟨_, x i⟩

theorem pay_eq {α : Sample → Type u} {x y : ∀ i, α i} :
    pay j x = pay j y ↔ ∀ᶠ i in base j, x i = y i :=
  geq.trans ⟨fun h => h.mono fun _ h => dyn_inj h, fun h => h.mono fun _ => congrArg _⟩

theorem tok_pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) :
    tok (pay j x) = g j α := rfl

theorem pay_reidx {α : Sample → Type u} (r : Reidx j) (x : ∀ i, α i) :
    pay r.stage (fun i => x (r i)) = pay j x := g_reidx r (fun i => D.mk _ (x i))

theorem exists_pay_here {α : Sample → Type u} {d : G D} (h : tok d = g j α)
    (hs : support d ≤ j) :
    ∃ r : Reidx j, r.stage = j ∧ ∃ x : ∀ i, α (r i), pay r.stage x = d := by

  obtain ⟨d,rfl⟩ := support_le hs
  have h' : (fun i => (d i).type) =ᶠ[base j] α := geq.mp h
  obtain ⟨r, hj, hr⟩ := reindex_of_eventually h'
  refine ⟨r, hj, fun i => cast (hr i) (d (r i)).val, Eq.trans ?_ (g_reidx r d)⟩
  apply geq.mpr
  apply Filter.Eventually.of_forall
  intro i
  exact (D.mk.injEq ..).mpr ⟨(hr i).symm, cast_heq ..⟩

theorem exists_pay {α : Sample → Type u} {d : G D} (h : tok d = g j α) :
    ∃ r : Reidx j, ∃ x : ∀ i, α (r i), pay r.stage x = d := by
  let p := Reidx.grow (Stage.le_joint_left j (support d))
  obtain ⟨r,_,x,e⟩ := exists_pay_here (h.trans (g_reidx p α).symm) (Stage.le_joint_right ..)
  exact ⟨p.comp r,x,e⟩

def Fiber (A : G (Type u)) := {d : G D // tok d = A}

instance (A : G (Type u)) : Small.{u} (Fiber A) := by
  obtain ⟨j,α,rfl⟩ := g_surj _ A
  let f : (Σ r : Reidx j, ∀ i, α (r i)) → Fiber (g j α) :=
    fun p => ⟨pay p.1.stage p.2, (tok_pay p.1.stage p.2).trans (g_reidx p.1 α)⟩
  apply small_of_surjective (f := f)
  rintro ⟨d,hd⟩
  obtain ⟨r,x,hx⟩ := exists_pay hd
  exact ⟨⟨r,x⟩, Subtype.ext hx⟩

def gc (α : Type u) (x : α) := g .first fun _ => x

theorem gc_inj (α : Type u) : Function.Injective (gc α) :=
  fun _ _ h => (geq.mp h).exists.choose_spec

def payC (α : Type u) (x : G α) : G D := G.map (D.mk α) x

theorem payC_tok (α : Type u) (x : G α) : tok (payC α x) = gc _ α := by
  obtain ⟨_,_,rfl⟩ := g_surj _ x; rfl

def payCEquiv (α : Type u) : G α ≃ Fiber (gc _ α) :=
  Equiv.ofBijective (fun x => ⟨payC α x, payC_tok α x⟩) (by
    constructor
    · intro x y h
      obtain ⟨_,x,y,rfl,rfl⟩ := pair_surj x y
      exact geq.mpr (pay_eq.mp (congrArg Subtype.val h))
    · rintro ⟨d,hd⟩
      obtain ⟨r,x,hx⟩ := exists_pay hd
      exact ⟨g r.stage x, Subtype.ext hx⟩)

inductive U (α : Type u)
  | standard (x : α)
  | exotic (d : G α) (new : ∀ x, d ≠ gc α x)

def image {α : Type u} : U α → G α
  | .standard x => gc α x
  | .exotic x _ => x

theorem image_bijective (α : Type u) : Function.Bijective (@image α) := by
  constructor
  · rintro (x|⟨x,hx⟩) (y|⟨y,hy⟩) h
    · exact congrArg U.standard (gc_inj _ h)
    · exact (hy x h.symm).elim
    · exact (hx y h).elim
    · exact (U.exotic.injEq ..).mpr h
  · intro d
    by_cases h : ∃ x, d = gc α x
    · obtain ⟨x,rfl⟩ := h; exact ⟨.standard x,rfl⟩
    · exact ⟨.exotic d (fun x he => h ⟨x,he⟩),rfl⟩

def Carrier : U (Type u) → Type u
  | .standard α => U α
  | .exotic d _ => Shrink.{u} (Fiber d)

def fiberEquiv : (I : U (Type u)) → Carrier I ≃ Fiber (image I)
  | .standard α => (Equiv.ofBijective _ (image_bijective α)).trans (payCEquiv α)
  | .exotic d _ => (equivShrink (Fiber d)).symm

end GermKit

open GermKit

abbrev Obj.{i} := Carrier (.standard (Type i))

abbrev Obj.El (I : Obj.{u}) : Type u := Carrier I

instance : CoeSort Obj (Type u) := ⟨Obj.El⟩

abbrev fixed (α : Type u) : Obj := U.standard α

abbrev Hy (α : Type u) := (fixed α).El

abbrev std {α : Type u} (x : α) : Hy α := U.standard x

namespace Obj

def token (I : Obj.{u}) : G (Type u) := image I

def store (I : Obj.{u}) : I ≃ Fiber I.token := fiberEquiv I

theorem token_injective : Function.Injective token := (image_bijective _).1

theorem token_surjective : Function.Surjective token := (image_bijective _).2

end Obj

def payload {I : Obj.{u}} (x : I) : G D := (I.store x).1

theorem tok_payload {I : Obj.{u}} (x : I) : tok (payload x) = I.token :=
  (I.store x).2

theorem payload_inj {I : Obj.{u}} : Function.Injective (payload (I := I)) :=
  fun _ _ h => I.store.injective (Subtype.ext h)

def fromPayload (I : Obj.{u}) (d : G D) (h : tok d = I.token) : I :=
  I.store.symm ⟨d,h⟩

theorem payload_fromPayload (I : Obj.{u}) (d : G D) (h : tok d = I.token) :
    payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d,h⟩)

def germEquiv (α : Type u) : Hy α ≃ G α :=
  Equiv.ofBijective _ (image_bijective α)

theorem payload_hy {α : Type u} (x : Hy α) :
    payload x = payC α (germEquiv α x) := rfl

def germ (j : Stage) {α : Type u} (x : Sample → α) : Hy α :=
  (germEquiv α).symm (g j x)

theorem germ_eq {α : Type u} {x y : Sample → α} :
    germ j x = germ j y ↔ x =ᶠ[base j] y :=
  (germEquiv α).symm.injective.eq_iff.trans geq

theorem germ_const (j : Stage) {α : Type u} (x : α) :
    germ j (fun _ => x) = std x := (germEquiv α).symm_apply_apply (std x)

def Rep (j : Stage) {I : Obj.{u}} {α : Sample → Type u} (x : I) (y : ∀ i, α i) : Prop :=
  payload x = pay j y

theorem rep_hy {α : Type u} {x : Hy α} {y : Sample → α} :
    Rep j x y ↔ germEquiv _ x = g j y :=
  ⟨fun h => (payCEquiv _).injective (Subtype.ext h),
   fun h => congrArg (payC _) h⟩

theorem rep_std (j : Stage) {α : Type u} (x : α) : Rep j (std x) (fun _ => x) :=
  rfl

theorem rep_germ (j : Stage) {α : Type u} (x : Sample → α) : Rep j (germ j x) x :=
  rep_hy.mpr ((germEquiv α).apply_symm_apply _)

theorem rep_obj {I : Obj.{u}} {α : Sample → Type u} :
    Rep j I α ↔ I.token = g j α := rep_hy

section
variable {I : Obj.{u}} {α : Sample → Type u} {x : I} {y : ∀ i, α i}

theorem Rep.type (h : Rep j x y) : Rep j I α := rep_obj.mpr (by
  rw [← tok_payload x, h, tok_pay j])

theorem Rep.reidx (h : Rep j x y) (r : Reidx j) :
    Rep r.stage x (fun i => y (r i)) := h.trans (pay_reidx r y).symm

theorem Rep.exists_rep (h : Rep j I α) (x : I) :
    ∃ r : Reidx j, ∃ y : ∀ i, α (r i), Rep r.stage x y := by
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans (rep_obj.mp h))
  exact ⟨r,y,e.symm⟩

theorem Rep.exists_represented (h : Rep j I α) (y : ∀ i, α i) :
    ∃ x : I, Rep j x y :=
  ⟨_,payload_fromPayload I (pay j y) ((tok_pay j y).trans (rep_obj.mp h).symm)⟩

theorem Rep.eq_iff {x' : I} {y' : ∀ i, α i} (h : Rep j x y) (h' : Rep j x' y') :
    x = x' ↔ ∀ᶠ i in base j, y i = y' i := by
  rw [← payload_inj.eq_iff, h, h', pay_eq]

end
end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.NSA.Runtime
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel
variable {j : Stage}

def sealImpl {α : Sort u} (a : α) : {x // x = a} := ⟨a,rfl⟩

def sealOp {α : Sort u} (a : α) : α := (sealImpl a).val

theorem sealOp_eq {α : Sort u} (a : α) : sealOp a = a := (sealImpl a).property

def truthData (p : Prop) := std p

namespace Transfer

def Tr (j : Stage) (p : Prop) (q : Sample → Prop) := p ↔ ∀ᶠ i in base j, q i

def Use (p : Prop) := p

theorem Tr.use {p : Prop} : Tr j (Use p) (fun _ => p) :=
  eventually_const.symm

theorem finish (p : Prop) (q : Sample → Prop) (t : Tr j p q) (h : ∀ i, q i) : p :=
  t.mpr (Filter.Eventually.of_forall h)

def Need (j b : Stage) (p : Prop) := b ≤ j → p

theorem doneBase (j : Stage) (p : Prop) (h : p) : Need j .first p := fun _ => h

theorem doneClose (b : Stage) (p : Prop) (h : ∀ j, Need j b p) : p := h b le_rfl

def charge (b : Stage) (I : Obj.{u}) (x : I) :=
  b.joint (GermKit.support (payload x))

theorem discharge (b : Stage) (p : Prop) (I : Obj.{u}) (x : I) (a : Sample → Type u)
    (t : Rep j I a)
    (f : ∀ (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y → Need r.stage b p) :
    Need j b p :=
  let ⟨r,y,h⟩ := t.exists_rep x
  fun e => f r y h (e.trans r.le)

theorem dischargeFixed (b : Stage) (p : Prop) (I : Obj.{u}) (x : I) (a : Type u)
    (t : Rep j I (fun _ => a))
    (f : ∀ (y : Sample → a), Rep j x y → Need j b p) :
    Need j (charge b I x) p := by
  intro e
  obtain ⟨r,hr,y,hy⟩ := GermKit.exists_pay_here
    ((tok_payload x).trans (rep_obj.mp t)) ((Stage.le_joint_right ..).trans e)
  have : Rep r.stage x y := hy.symm
  rw [hr] at this
  exact f y this ((Stage.le_joint_left ..).trans e)

theorem dischargeProof (b : Stage) (p q : Prop) (h : q) (a : Sample → Prop)
    (t : Tr j q a)
    (f : ∀ (r : Reidx j), (∀ i, a (r i)) → Need r.stage b p) :
    Need j b p :=
  let ⟨r,_,g⟩ := reindex_of_eventually (t.mp h)
  fun e => f r g (e.trans r.le)

theorem tr_const (p : Prop) : Tr j p (fun _ => p) :=
  eventually_const.symm

theorem tr_std (α : Type u) (x : α) : Rep j (std x) (fun _ => x) := rep_std j _

theorem tr_eq (I : Obj.{u}) (a : Sample → Type u) (x y : I)
    (x' y' : ∀ i, a i) (h : Rep j x x') (g : Rep j y y') :
    Tr j (x=y) (fun i => x' i = y' i) :=
  h.eq_iff g

theorem tr_and (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p ∧ q) (fun i => p' i ∧ q' i) :=
  (and_congr h g).trans eventually_and.symm

theorem tr_or (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p ∨ q) (fun i => p' i ∨ q' i) :=
  (or_congr h g).trans Ultrafilter.eventually_or.symm

theorem tr_not (p : Prop) (p' : Sample → Prop) (h : Tr j p p') :
    Tr j (¬ p) (fun i => ¬ p' i) :=
  (not_congr h).trans Ultrafilter.eventually_not.symm

theorem tr_arrow (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p → q) (fun i => p' i → q' i) := by
  simpa [imp_iff_not_or] using tr_or _ _ _ _ (tr_not _ _ h) g

theorem tr_iff (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :

    Tr j (p ↔ q) (fun i => p' i ↔ q' i) := by
  have u : ∀ᶠ i in base j, (p ↔ p' i) := by
    by_cases hp : p
    · exact (h.mp hp).mono fun _ hi => iff_of_true hp hi
    · exact ((tr_not _ _ h).mp hp).mono fun _ hi => iff_of_false hp hi
  have v : ∀ᶠ i in base j, (q ↔ q' i) := by
    by_cases hq : q
    · exact (g.mp hq).mono fun _ hi => iff_of_true hq hi
    · exact ((tr_not _ _ g).mp hq).mono fun _ hi => iff_of_false hq hi
  exact eventually_const.symm.trans
    (eventually_congr ((u.and v).mono fun _ h => iff_congr h.1 h.2))

private theorem reidx_ev (r : Reidx j) {p : Sample → Prop} :
    (∀ᶠ i in base r.stage, p (r i)) ↔ ∀ᶠ i in base j, p i :=
  eventually_congr (r.eqv.mono fun _ h => iff_of_eq (congrArg p h))

theorem tr_ex (I : Obj.{u}) (a : Sample → Type u) (p : I → Prop) (q : ∀ i, a i → Prop)
    (h : Rep j I a)
    (f : ∀ (x : I) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Tr r.stage (p x) (fun i => q (r i) (y i))) :
    Tr j (∃ x, p x) (fun i => ∃ y, q i y) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨r,y,e⟩ := h.exists_rep x
    apply (reidx_ev r).mp
    exact ((f x r y e).mp hx).mono fun i hi => ⟨y i,hi⟩

  · intro he
    obtain ⟨r,_,hr⟩ := reindex_of_eventually he
    let y := fun i => (hr i).choose
    obtain ⟨x,hxy⟩ := (h.reidx r).exists_represented y
    exact ⟨x,(f x r y hxy).mpr (Filter.Eventually.of_forall fun i => (hr i).choose_spec)⟩

theorem tr_fact (p : Prop) (q : Sample → Prop) (h : Tr j p q) :
    Tr j (Fact p) q := fact_iff.trans h

theorem tr_nonempty (I : Obj.{u}) (a : Sample → Type u) (h : Rep j I a) :
    Tr j (Nonempty I) (fun i => Nonempty (a i)) := by
  simpa using tr_ex I a (fun _ => True) (fun _ _ => True) h
    (fun _ _ _ _ => tr_const True)

theorem tr_all (I : Obj.{u}) (a : Sample → Type u) (p : I → Prop) (q : ∀ i, a i → Prop)
    (h : Rep j I a)
    (f : ∀ (x : I) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Tr r.stage (p x) (fun i => q (r i) (y i))) :
    Tr j (∀ x, p x) (fun i => ∀ y, q i y) := by
  have t := tr_not _ _ (tr_ex I a (fun x => ¬ p x) (fun i y => ¬ q i y) h
    (fun x r y g => tr_not _ _ (f x r y g)))
  simpa using t

theorem tr_imp (p : Prop) (q : Sample → Prop) (b : p → Prop) (c : ∀ i, q i → Prop)
    (h : Tr j p q)
    (f : ∀ (x : p) (r : Reidx j) (y : ∀ i, q (r i)), Tr r.stage (b x) (fun i => c (r i) (y i))) :
    Tr j (∀ x, b x) (fun i => ∀ y, c i y) := by
  by_cases hp : p
  · obtain ⟨r,_,hr⟩ := reindex_of_eventually (h.mp hp)
    exact (forall_prop_of_true hp).trans (((f hp r hr).trans
      (eventually_congr (Filter.Eventually.of_forall fun i => (forall_prop_of_true (hr i)).symm))).trans
        (reidx_ev r (p:=fun i => ∀ y, c i y)))

  · exact iff_of_true (fun x => (hp x).elim)
      (((tr_not _ _ h).mp hp).mono fun _ hi y => (hi y).elim)

theorem rep_truthData (p : Prop) (q : Sample → Prop) (h : Tr j p q) :
    Rep j (truthData p) q := by
  apply rep_hy.mpr
  change GermKit.g j (fun _ => p) = GermKit.g j q
  apply GermKit.geq.mpr
  change ∀ᶠ i in base j, p = q i
  simpa [eq_iff_iff] using (tr_iff _ _ _ _ (tr_const p) h).mp Iff.rfl

theorem rep_rewrite (I : Obj.{u}) (x y : I) (h : x = y)
    (a : Sample → Type u) (s : ∀ i, a i) (p : Rep j y s) : Rep j x s :=
  h.symm ▸ p

theorem tr_rewrite (x y : Prop) (h : x = y)
    (s : Sample → Prop) (p : Tr j y s) : Tr j x s :=
  h.symm ▸ p

namespace Prog

open GermKit

abbrev Env (Γ : Type u) := Hy (Option Γ)

def Models (j : Stage) {Γ : Type u} (e : Env Γ) (s : Sample → Γ) :=
  germEquiv _ e = g j (fun i => some (s i))

def empty : Env Unit := std (some ())

theorem models_empty : Models j empty (fun _ => ()) := rfl

def pushDyn {Γ : Type u} (α : Γ → Type v) (γ : Option Γ) (d : D) :
    Option (Sigma α) :=
  γ.bind fun s => by
    classical
    exact if h : d.type = α s then some ⟨s,cast h d.val⟩ else none

theorem pushDyn_some {Γ : Type u} (α : Γ → Type v) (s : Γ) (y : α s) :
    pushDyn α (some s) ⟨_,y⟩ = some ⟨s,y⟩ := by
  simp [pushDyn]

def pushImpl (Γ : Type u) (α : Γ → Type v) (I : Obj.{v})
    (e : Env Γ) (x : I) : Env (Sigma α) :=
  (germEquiv _).symm
    (G.map₂ (pushDyn α) (germEquiv _ e) (payload x))

def push := sealOp pushImpl.{u,v}

theorem push_impl : push.{u,v} = pushImpl := sealOp_eq _

theorem models_push (Γ : Type u) (α : Γ → Type v) (I : Obj.{v})
    (e : Env Γ) (x : I) (s : Sample → Γ) (y : ∀ i, α (s i))
    (t : Models j e s) (h : Rep j x y) :
    Models j (push Γ α I e x) (fun i => ⟨s i, y i⟩) := by
  rw [push_impl]
  unfold Models pushImpl
  rw [Equiv.apply_symm_apply, h, t]
  exact geq.mpr (Filter.Eventually.of_forall fun i => pushDyn_some α (s i) (y i))

def assertDyn {Γ : Type u} (P : Γ → Prop) (γ : Option Γ) : Option (Subtype P) :=
  γ.bind fun s => by classical exact if h : P s then some ⟨s,h⟩ else none

def assumeProofImpl (Γ : Type u) (P : Γ → Prop) (_p : Prop)
    (e : Env Γ) (_x : _p) : Env (Subtype P) :=
  (germEquiv _).symm (G.map (assertDyn P) (germEquiv _ e))

def assumeProof := sealOp assumeProofImpl.{u}

theorem assumeProof_impl : assumeProof.{u} = assumeProofImpl := sealOp_eq _

theorem models_assumeProof (Γ : Type u) (P : Γ → Prop) (p : Prop)
    (e : Env Γ) (x : p)
    (s : Sample → Γ) (y : ∀ i, P (s i))
    (t : Models j e s) :
    Models j (assumeProof Γ P p e x) (fun i => ⟨s i,y i⟩) := by
  rw [assumeProof_impl]
  unfold Models assumeProofImpl
  rw [Equiv.apply_symm_apply, t]
  change g j (fun i => assertDyn P (some (s i))) = _
  exact geq.mpr (Filter.Eventually.of_forall fun i => by
    simp [assertDyn, y i])

theorem Models.reidx {Γ : Type u} {e : Env Γ} {s : Sample → Γ}
    (t : Models j e s) (r : Reidx j) :
    Models r.stage e (fun i => s (r i)) := t.trans (g_reidx _ _).symm

def readTypeImpl (Γ : Type u) (F : Γ → Type v) (e : Env Γ) : Obj.{v} :=
  (germEquiv _).symm
    (G.map (fun γ => Option.elim γ PEmpty F) (germEquiv _ e))

def readType := sealOp readTypeImpl.{u,v}

theorem readType_impl : readType.{u,v} = readTypeImpl := sealOp_eq _

theorem rep_readType (Γ : Type u) (F : Γ → Type v)
    (e : Env Γ) (s : Sample → Γ) (t : Models j e s) :
    Rep j (readType Γ F e) (fun i => F (s i)) := by
  apply rep_hy.mpr
  rw [readType_impl]
  unfold readTypeImpl
  rw [Equiv.apply_symm_apply, t]
  rfl

def readPropImpl (Γ : Type u) (F : Γ → Prop) (e : Env Γ) :=
  Germ.LiftPred (fun γ => Option.elim γ False F) (germEquiv _ e).1

def readProp := sealOp readPropImpl.{u}

theorem readProp_impl : readProp.{u} = readPropImpl := sealOp_eq _

theorem tr_readProp (Γ : Type u) (F : Γ → Prop)
    (e : Env Γ) (s : Sample → Γ) (t : Models j e s) :
    Tr j (readProp Γ F e) (fun i => F (s i)) := by
  rw [readProp_impl]
  unfold readPropImpl
  rw [t]
  exact Iff.rfl

def result {Γ : Type u} {α : Γ → Type v} (f : ∀ s, α s)
    (e : Env Γ) : G D :=
  G.map (fun γ => Option.elim γ ⟨PUnit, PUnit.unit⟩ (fun s => ⟨_,f s⟩)) (germEquiv _ e)

theorem result_ok {Γ : Type u} {α : Γ → Type v} (f : ∀ s, α s)
    {e : Env Γ} {s : Sample → Γ} (t : Models j e s) :
    result f e = pay j (fun i => f (s i)) := by
  unfold result
  rw [t]
  rfl

def Fits (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v}) :=
  tok (result f e) = I.token

theorem fits (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v})
    (s : Sample → Γ) (t : Models j e s)
    (ti : Rep j I (fun i => α (s i))) :
    Fits Γ α f e I := by
  unfold Fits
  rw [result_ok f t, tok_pay, rep_obj.mp ti]

def readImpl (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v})
    (h : Fits Γ α f e I) : I :=
  fromPayload I (result f e) h

def read := sealOp readImpl.{u,v}

theorem read_impl : read.{u,v} = readImpl := sealOp_eq _

theorem rep_read (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v}) (h : Fits Γ α f e I)
    (s : Sample → Γ) (t : Models j e s) :
    Rep j (read Γ α f e I h) (fun i => f (s i)) := by
  rw [read_impl]
  exact (payload_fromPayload ..).trans (result_ok f t)

end Prog
end Transfer
end OAI.NumberTheory.RankCircuits.NSA
end

/- Internal values use explicit transfer programs. Program shapes were checked against
   cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf.
   Adapted with shorter proofs from representations at common stages. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
theorem exists_rep_hy {α : Type u} (x : Hy α) :
    ∃ j, ∃ y : Sample → α, Rep j x y :=
  let ⟨_,_,h⟩ := g_surj _ (germEquiv _ x)
  ⟨_,_,rep_hy.mpr h.symm⟩

theorem pair_rep_hy {α : Type u} {β : Type v} (x : Hy α) (y : Hy β) :
    ∃ j, ∃ a : Sample → α, ∃ b : Sample → β, Rep j x a ∧ Rep j y b :=
  let ⟨_,_,_,h,g⟩ := pair_surj (germEquiv _ x) (germEquiv _ y)
  ⟨_,_,_,rep_hy.mpr h.symm,rep_hy.mpr g.symm⟩

theorem Rep.unique {j : Stage} {I : Obj.{u}} {x z : I} {α : Sample → Type u} {y : ∀ i, α i}
    (hx : Rep j x y) (hz : Rep j z y) :
    x = z :=
  payload_inj (hx.trans hz.symm)

def Arr (A : Obj.{u}) (B : Obj.{v}) : Obj :=
  readType ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 → ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B)

set_option maxHeartbeats 1500000 in
theorem rep_arr {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB) :
    Rep j (Arr A B) (fun i => (aA i) → (aB i)) :=
  rep_readType ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 → ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB)

def ieval {A : Obj.{u}} {B : Obj.{v}} (f : Arr A B) (x : A) : B :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → ρ.2))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 → ρ.2) (Arr A B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) f) x) B (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
    obtain ⟨r2, af, hf⟩ := (rep_arr (hA.reidx r1) hB).exists_rep f
    obtain ⟨r3, ax, hx⟩ := (((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A _ x _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hf.reidx r3)) hx) ((hB.reidx r2).reidx r3))

set_option maxHeartbeats 1500000 in
theorem rep_ieval {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB)
    {f : Arr A B} {af : (i : Sample) → (aA i) → (aB i)} (hf : Rep j f af)
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax) :
    Rep j (ieval f x) (fun i => (af i) (ax i)) :=
  rep_read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → ρ.2))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 → ρ.2) (Arr A B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) f) x) B _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A _ x _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hf) hx)

instance {A : Obj.{u}} {B : Obj.{v}} : CoeFun (Arr A B) (fun _ => A → B) := ⟨ieval⟩

theorem arr_ext {A : Obj.{u}} {B : Obj.{v}} {f g : Arr A B} : (∀ x, f x = g x) → f = g := by
  intro h
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy A B
  obtain ⟨r,F,hf⟩ := (rep_arr ha hb).exists_rep f
  obtain ⟨s,G,hg⟩ := ((rep_arr ha hb).reidx r).exists_rep g
  have ha' := (ha.reidx r).reidx s
  have hb' := (hb.reidx r).reidx s
  apply ((hf.reidx s).eq_iff hg).mpr
  have e := tr_all A _ (fun x => f x = g x) (fun i x => F (s i) x = G i x) ha' (by
    intro x t y hy
    exact (rep_ieval (ha'.reidx t) (hb'.reidx t) ((hf.reidx s).reidx t) hy).eq_iff
      (rep_ieval (ha'.reidx t) (hb'.reidx t) (hg.reidx t) hy))
  exact (e.mp h).mono fun _ hx => funext hx

def iid (A : Obj.{u}) : Arr A A :=
  Prog.read ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → ρ.2) (fun ρ => @id ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) (Arr A A) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) (rep_arr hA hA))

set_option maxHeartbeats 1500000 in
theorem rep_iid {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA) :
    Rep j (iid A) (fun i => @id (aA i)) :=
  rep_read ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → ρ.2) (fun ρ => @id ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) (Arr A A) _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA)

def icomp {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}} (g : Arr B C) (f : Arr A B) : Arr A C :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w))) × (ρ.1.2 → ρ.2))) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (push ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr A B) (push ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w)) (fun ρ => ρ.1.2 → ρ.2) (Arr B C) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun _ => Type w) (fixed (Type w)) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) C) g) f) (Arr A C) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
    obtain ⟨r2, aC, hC⟩ := (rep_std r1.stage (Type w)).exists_rep C
    obtain ⟨r3, ag, hg⟩ := (rep_arr (hB.reidx r2) hC).exists_rep g
    obtain ⟨r4, af, hf⟩ := (rep_arr (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)).exists_rep f
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr A B) _ f _ _ (models_push ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w)) (fun ρ => ρ.1.2 → ρ.2) (Arr B C) _ g _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun _ => Type w) (fixed (Type w)) _ C _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r4.stage)) ((((hA.reidx r1).reidx r2).reidx r3).reidx r4)) (((hB.reidx r2).reidx r3).reidx r4)) ((hC.reidx r3).reidx r4)) (hg.reidx r4)) hf) (rep_arr ((((hA.reidx r1).reidx r2).reidx r3).reidx r4) ((hC.reidx r3).reidx r4)))

set_option maxHeartbeats 1500000 in
theorem rep_icomp {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB)
    {C : Obj.{w}} {aC : (i : Sample) → Type w} (hC : Rep j C aC)
    {g : Arr B C} {ag : (i : Sample) → (aB i) → (aC i)} (hg : Rep j g ag)
    {f : Arr A B} {af : (i : Sample) → (aA i) → (aB i)} (hf : Rep j f af) :
    Rep j (icomp g f) (fun i => (ag i) ∘ (af i)) :=
  rep_read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w))) × (ρ.1.2 → ρ.2))) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (push ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr A B) (push ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w)) (fun ρ => ρ.1.2 → ρ.2) (Arr B C) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun _ => Type w) (fixed (Type w)) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) C) g) f) (Arr A C) _ _ (models_push ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w))) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr A B) _ f _ _ (models_push ((_ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (Type w)) (fun ρ => ρ.1.2 → ρ.2) (Arr B C) _ g _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun _ => Type w) (fixed (Type w)) _ C _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hC) hg) hf)

def iconst {B : Obj.{v}} (A : Obj.{u}) (y : B) : Arr A B :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.2)) (fun ρ => ρ.1.1.2 → ρ.1.2) (fun ρ => fun _ : ρ.1.1.2 => ρ.2) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.2) B (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) y) (Arr A B) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
    obtain ⟨r2, ay, hy⟩ := hB.exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.2) B _ y _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hy) (rep_arr ((hA.reidx r1).reidx r2) (hB.reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_iconst {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB)
    {y : B} {ay : (i : Sample) → (aB i)} (hy : Rep j y ay) :
    Rep j (iconst A y) (fun i => fun _ : (aA i) => (ay i)) :=
  rep_read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.2)) (fun ρ => ρ.1.1.2 → ρ.1.2) (fun ρ => fun _ : ρ.1.1.2 => ρ.2) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.2) B (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) y) (Arr A B) _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.2) B _ y _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hy)

section
variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}
@[simp] theorem iid_apply (x : A) : iid A x = x := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ax, hx⟩ := hA.exists_rep x
  exact ((rep_ieval (hA.reidx r1) (hA.reidx r1) (rep_iid (hA.reidx r1)) hx).eq_iff hx).mpr (Eventually.of_forall fun _ => rfl)

@[simp] theorem icomp_apply (g : Arr B C) (f : Arr A B) (x : A) : icomp g f x = g (f x) := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
  obtain ⟨r2, aC, hC⟩ := (rep_std r1.stage (Type w)).exists_rep C
  obtain ⟨r3, ag, hg⟩ := (rep_arr (hB.reidx r2) hC).exists_rep g
  obtain ⟨r4, af, hf⟩ := (rep_arr (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)).exists_rep f
  obtain ⟨r5, ax, hx⟩ := (((((hA.reidx r1).reidx r2).reidx r3).reidx r4)).exists_rep x
  exact ((rep_ieval (((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (((hC.reidx r3).reidx r4).reidx r5) (rep_icomp (((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((((hB.reidx r2).reidx r3).reidx r4).reidx r5) (((hC.reidx r3).reidx r4).reidx r5) ((hg.reidx r4).reidx r5) (hf.reidx r5)) hx).eq_iff (rep_ieval ((((hB.reidx r2).reidx r3).reidx r4).reidx r5) (((hC.reidx r3).reidx r4).reidx r5) ((hg.reidx r4).reidx r5) (rep_ieval (((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((((hB.reidx r2).reidx r3).reidx r4).reidx r5) (hf.reidx r5) hx))).mpr (Eventually.of_forall fun _ => rfl)

@[simp] theorem iconst_apply (y : B) (x : A) : iconst A y x = y := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
  obtain ⟨r2, ay, hy⟩ := hB.exists_rep y
  obtain ⟨r3, ax, hx⟩ := (((hA.reidx r1).reidx r2)).exists_rep x
  exact ((rep_ieval (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (rep_iconst (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (hy.reidx r3)) hx).eq_iff (hy.reidx r3)).mpr (Eventually.of_forall fun _ => rfl)
end

def ProdObj (A : Obj.{u}) (B : Obj.{v}) : Obj :=
  readType ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B)

set_option maxHeartbeats 1500000 in
theorem rep_prod {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB) :
    Rep j (ProdObj A B) (fun i => (aA i) × (aB i)) :=
  rep_readType ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB)

def ipair {A : Obj.{u}} {B : Obj.{v}} (x : A) (y : B) : ProdObj A B :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2))) × (ρ.1.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2,ρ.2)) (push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2) B (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2) A (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) x) y) (ProdObj A B) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
    obtain ⟨r2, ax, hx⟩ := ((hA.reidx r1)).exists_rep x
    obtain ⟨r3, ay, hy⟩ := ((hB.reidx r2)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2) B _ y _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2) A _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hx.reidx r3)) hy) (rep_prod (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_ipair {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB)
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax)
    {y : B} {ay : (i : Sample) → (aB i)} (hy : Rep j y ay) :
    Rep j (ipair x y) (fun i => ((ax i),(ay i))) :=
  rep_read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2))) × (ρ.1.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2,ρ.2)) (push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2) B (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2) A (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) x) y) (ProdObj A B) _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2)) (fun ρ => ρ.1.2) B _ y _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2) A _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hx) hy)

def ifst {A : Obj.{u}} {B : Obj.{v}} (z : ProdObj A B) : A :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 × ρ.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) z) A (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
    obtain ⟨r2, az, hz⟩ := (rep_prod (hA.reidx r1) hB).exists_rep z
    exact fits _ _ _ _ _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hz) ((hA.reidx r1).reidx r2))

set_option maxHeartbeats 1500000 in
theorem rep_ifst {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB)
    {z : ProdObj A B} {az : (i : Sample) → (aA i) × (aB i)} (hz : Rep j z az) :
    Rep j (ifst z) (fun i => (az i).1) :=
  rep_read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 × ρ.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) z) A _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hz)

def isnd {A : Obj.{u}} {B : Obj.{v}} (z : ProdObj A B) : B :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 × ρ.2)) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) z) B (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
    obtain ⟨r2, az, hz⟩ := (rep_prod (hA.reidx r1) hB).exists_rep z
    exact fits _ _ _ _ _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hz) (hB.reidx r2))

set_option maxHeartbeats 1500000 in
theorem rep_isnd {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{v}} {aB : (i : Sample) → Type v} (hB : Rep j B aB)
    {z : ProdObj A B} {az : (i : Sample) → (aA i) × (aB i)} (hz : Rep j z az) :
    Rep j (isnd z) (fun i => (az i).2) :=
  rep_read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 × ρ.2)) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) z) B _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v)) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) _ z _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hz)

section
variable {A : Obj.{u}} {B : Obj.{v}}
@[simp] theorem ifst_ipair (x : A) (y : B) : ifst (ipair x y) = x := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
  obtain ⟨r2, ax, hx⟩ := ((hA.reidx r1)).exists_rep x
  obtain ⟨r3, ay, hy⟩ := ((hB.reidx r2)).exists_rep y
  exact ((rep_ifst (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (rep_ipair (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (hx.reidx r3) hy)).eq_iff (hx.reidx r3)).mpr (Eventually.of_forall fun _ => rfl)
@[simp] theorem isnd_ipair (x : A) (y : B) : isnd (ipair x y) = y := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
  obtain ⟨r2, ax, hx⟩ := ((hA.reidx r1)).exists_rep x
  obtain ⟨r3, ay, hy⟩ := ((hB.reidx r2)).exists_rep y
  exact ((rep_isnd (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (rep_ipair (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (hx.reidx r3) hy)).eq_iff hy).mpr (Eventually.of_forall fun _ => rfl)
@[simp] theorem ipair_eta (z : ProdObj A B) : ipair (ifst z) (isnd z) = z := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, aB, hB⟩ := (rep_std j (Type v)).exists_rep B
  obtain ⟨r2, az, hz⟩ := (rep_prod (hA.reidx r1) hB).exists_rep z
  exact ((rep_ipair ((hA.reidx r1).reidx r2) (hB.reidx r2) (rep_ifst ((hA.reidx r1).reidx r2) (hB.reidx r2) hz) (rep_isnd ((hA.reidx r1).reidx r2) (hB.reidx r2) hz)).eq_iff hz).mpr (Eventually.of_forall fun _ => rfl)

def prodEquiv : (A × B) ≃ (ProdObj A B).El where
  toFun z := ipair z.1 z.2
  invFun z := (ifst z,isnd z)
  left_inv _ := by simp
  right_inv _ := by simp
end

def Truth (p : Hy Prop) : Prop :=
  readProp ((_ : PUnit.{1}) × (Prop)) (fun ρ => ρ.2) (push PUnit.{1} (fun _ => Prop) (fixed Prop) empty p)

set_option maxHeartbeats 1500000 in
theorem rep_truth {j : Stage}
    {p : Hy Prop} {ap : (i : Sample) → Prop} (hp : Rep j p ap) :
    Tr j (Truth p) (fun i => (ap i)) :=
  tr_readProp ((_ : PUnit.{1}) × (Prop)) (fun ρ => ρ.2) (push PUnit.{1} (fun _ => Prop) (fixed Prop) empty p) _ (models_push PUnit.{1} (fun _ => Prop) (fixed Prop) _ p _ _ (models_empty (j := j)) hp)

@[simp] theorem truth_std (p : Prop) : Truth (std p) ↔ p :=
  (rep_truth (rep_std .first p)).trans eventually_const

theorem truth_ext {p q : Hy Prop} : (Truth p ↔ Truth q) → p = q := by
  intro h
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  apply (ha.eq_iff hb).mpr
  exact ((tr_iff _ _ _ _ (rep_truth ha) (rep_truth hb)).mp h).mono fun _ h => propext h

@[simp] theorem std_truth (p : Hy Prop) : std (Truth p) = p := truth_ext (truth_std _)

abbrev IPred (A : Obj) : Obj := Arr A (fixed Prop)
instance {A : Obj} : Membership A (IPred A) := ⟨fun p x => Truth (p x)⟩

theorem ipred_ext {A : Obj} {p q : IPred A} : (∀ x, x ∈ p ↔ x ∈ q) → p=q :=
  fun h => arr_ext fun x => truth_ext (h x)

def IsHFinite (A : Obj.{u}) : Prop :=
  readProp ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finite ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A)

set_option maxHeartbeats 1500000 in
theorem rep_finite {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA) :
    Tr j (IsHFinite A) (fun i => Finite (aA i)) :=
  tr_readProp ((_ : PUnit.{1}) × (Type u)) (fun ρ => Finite ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA)

abbrev HFinite (A : Obj) := Fact (IsHFinite A)

instance (α : Type u) [Finite α] : HFinite (fixed α) :=
  ⟨(rep_finite (rep_std .first α)).mpr (Eventually.of_forall fun _ => inferInstance)⟩

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (ProdObj A B) := by
  obtain ⟨j,α,β,hA,hB⟩ := pair_rep_hy A B
  refine ⟨(rep_finite (rep_prod hA hB)).mpr ?_⟩
  filter_upwards [(rep_finite hA).mp a.out, (rep_finite hB).mp b.out] with i hi hj
  exact inferInstanceAs (Finite (α i × β i))

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (Arr A B) := by
  obtain ⟨j,α,β,hA,hB⟩ := pair_rep_hy A B
  refine ⟨(rep_finite (rep_arr hA hB)).mpr ?_⟩
  filter_upwards [(rep_finite hA).mp a.out, (rep_finite hB).mp b.out] with i hi hj
  exact inferInstanceAs (Finite (α i → β i))

def hcard (A : Obj.{u}) : fixed ℕ :=
  Prog.read ((_ : PUnit.{1}) × (Type u)) (fun _ => ℕ) (fun ρ => Nat.card ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) (fixed ℕ) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) (rep_std j ℕ))

set_option maxHeartbeats 1500000 in
theorem rep_hcard {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA) :
    Rep j (hcard A) (fun i => Nat.card (aA i)) :=
  rep_read ((_ : PUnit.{1}) × (Type u)) (fun _ => ℕ) (fun ρ => Nat.card ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) (fixed ℕ) _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA)

def ISub {A : Obj.{u}} (p : IPred A) : Obj :=
  readType ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p)

set_option maxHeartbeats 1500000 in
theorem rep_isubtype {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {p : IPred A} {ap : (i : Sample) → (aA i) → Prop} (hp : Rep j p ap) :
    Rep j (ISub p) (fun i => Subtype (ap i)) :=
  rep_readType ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hp)

instance {A : Obj.{u}} [h : HFinite A] (p : IPred A) : HFinite (ISub p) := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ap, hp⟩ := (rep_arr hA (rep_std j Prop)).exists_rep p
  refine ⟨(rep_finite (rep_isubtype (hA.reidx r1) hp)).mpr ?_⟩
  filter_upwards [(rep_finite (hA.reidx r1)).mp h.out] with i hi
  exact inferInstanceAs (Finite (Subtype (ap i)))

def ival {A : Obj.{u}} {p : IPred A} (x : ISub p) : A :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (Subtype ρ.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) x) A (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, ap, hp⟩ := (rep_arr hA (rep_std j Prop)).exists_rep p
    obtain ⟨r2, ax, hx⟩ := (rep_isubtype (hA.reidx r1) hp).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r2.stage)) ((hA.reidx r1).reidx r2)) (hp.reidx r2)) hx) ((hA.reidx r1).reidx r2))

set_option maxHeartbeats 1500000 in
theorem rep_ival {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {p : IPred A} {ap : (i : Sample) → (aA i) → Prop} (hp : Rep j p ap)
    {x : ISub p} {ax : (i : Sample) → Subtype (ap i)} (hx : Rep j x ax) :
    Rep j (ival x) (fun i => (ax i).val) :=
  rep_read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (Subtype ρ.2)) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) x) A _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hp) hx)

theorem ival_mem {A : Obj.{u}} {p : IPred A} (x : ISub p) : ival x ∈ p := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ap, hp⟩ := (rep_arr hA (rep_std j Prop)).exists_rep p
  obtain ⟨r2, ax, hx⟩ := (rep_isubtype (hA.reidx r1) hp).exists_rep x
  apply (rep_truth (rep_ieval ((hA.reidx r1).reidx r2) (rep_std r2.stage Prop) (hp.reidx r2) (rep_ival ((hA.reidx r1).reidx r2) (hp.reidx r2) hx))).mpr
  exact Eventually.of_forall fun i => (ax i).property

theorem ival_inj {A : Obj.{u}} {p : IPred A} {x y : ISub p} : ival x = ival y → x = y := by
  intro e
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ap, hp⟩ := (rep_arr hA (rep_std j Prop)).exists_rep p
  obtain ⟨r2, ax, hx⟩ := (rep_isubtype (hA.reidx r1) hp).exists_rep x
  obtain ⟨r3, ay, hy⟩ := (rep_isubtype ((hA.reidx r1).reidx r2) (hp.reidx r2)).exists_rep y
  apply ((hx.reidx r3).eq_iff hy).mpr
  exact (((rep_ival (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) (hx.reidx r3)).eq_iff (rep_ival (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) hy)).mp e).mono fun i he => Subtype.ext he

def isub {A : Obj.{u}} {p : IPred A} (x : A) (h : x ∈ p) : ISub p :=
  Prog.read { ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (ρ.1.2)) // ρ.1.2 ρ.2 } (fun ρ => Subtype ρ.1.1.2) (fun ρ => @Subtype.mk ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) x) h) (ISub p) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, ap, hp⟩ := (rep_arr hA (rep_std j Prop)).exists_rep p
    obtain ⟨r2, ax, hx⟩ := ((hA.reidx r1)).exists_rep x
    obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((rep_truth (rep_ieval ((hA.reidx r1).reidx r2) (rep_std r2.stage Prop) (hp.reidx r2) hx)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) _ h _ ah (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hp.reidx r2).reidx r3)) (hx.reidx r3))) (rep_isubtype (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_isub {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {p : IPred A} {ap : (i : Sample) → (aA i) → Prop} (hp : Rep j p ap)
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax)
    (h : x ∈ p) (ah : ∀ i, (ap i) (ax i)) :
    Rep j (isub x h) (fun i => @Subtype.mk (aA i) (ap i) (ax i) (ah i)) :=
  rep_read { ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (ρ.1.2)) // ρ.1.2 ρ.2 } (fun ρ => Subtype ρ.1.1.2) (fun ρ => @Subtype.mk ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) x) h) (ISub p) _ _ (models_assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (ρ.1.2)) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) _ h _ ah (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hp) hx))

@[simp] theorem ival_isub {A : Obj.{u}} {p : IPred A} (x : A) (h : x ∈ p) : ival (isub x h) = x := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ap, hp⟩ := (rep_arr hA (rep_std j Prop)).exists_rep p
  obtain ⟨r2, ax, hx⟩ := ((hA.reidx r1)).exists_rep x
  obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((rep_truth (rep_ieval ((hA.reidx r1).reidx r2) (rep_std r2.stage Prop) (hp.reidx r2) hx)).mp h)
  exact ((rep_ival (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) (rep_isub (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) (hx.reidx r3) h ah)).eq_iff (hx.reidx r3)).mpr (Eventually.of_forall fun _ => rfl)

def subEquiv {A : Obj.{u}} (p : IPred A) : {x : A // x ∈ p} ≃ (ISub p).El where
  toFun x := isub _ x.2
  invFun y := ⟨_, ival_mem y⟩
  left_inv _ := Subtype.ext (ival_isub ..)
  right_inv _ := ival_inj (ival_isub ..)

def HFin (n : fixed ℕ) : Obj :=
  readType ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fin ρ.2) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n)

set_option maxHeartbeats 1500000 in
theorem rep_hfin {j : Stage}
    {n : Hy ℕ} {an : (i : Sample) → ℕ} (hn : Rep j n an) :
    Rep j (HFin n) (fun i => Fin (an i)) :=
  rep_readType ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fin ρ.2) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := j)) hn)

def hval {n : fixed ℕ} (x : HFin n) : fixed ℕ :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Fin ρ.2)) (fun _ => ℕ) (fun ρ => ρ.2.val) (push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fin ρ.2) (HFin n) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) x) (fixed ℕ) (by
    obtain ⟨j, an, hn⟩ := exists_rep_hy n
    obtain ⟨r1, ax, hx⟩ := (rep_hfin hn).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fin ρ.2) (HFin n) _ x _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r1.stage)) (hn.reidx r1)) hx) (rep_std r1.stage ℕ))

set_option maxHeartbeats 1500000 in
theorem rep_hval {j : Stage}
    {n : Hy ℕ} {an : (i : Sample) → ℕ} (hn : Rep j n an)
    {x : HFin n} {ax : (i : Sample) → Fin (an i)} (hx : Rep j x ax) :
    Rep j (hval x) (fun i => (ax i).val) :=
  rep_read ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Fin ρ.2)) (fun _ => ℕ) (fun ρ => ρ.2.val) (push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fin ρ.2) (HFin n) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) x) (fixed ℕ) _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fin ρ.2) (HFin n) _ x _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := j)) hn) hx)

instance (n : fixed ℕ) : HFinite (HFin n) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy n
  exact ⟨(rep_finite (rep_hfin h)).mpr (Eventually.of_forall fun _ => inferInstance)⟩

@[simp] theorem hcard_hFin (n : fixed ℕ) : hcard (HFin n) = n := by
  obtain ⟨j,a,h⟩ := exists_rep_hy n
  exact ((rep_hcard (rep_hfin h)).eq_iff h).mpr (Eventually.of_forall fun i => by simp)

def DArr {A : Obj.{u}} (B : Arr A (fixed (Type v))) : Obj :=
  readType ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B)

set_option maxHeartbeats 1500000 in
theorem rep_darr {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Arr A (fixed (Type v))} {aB : (i : Sample) → (aA i) → Type v} (hB : Rep j B aB) :
    Rep j (DArr B) (fun i => (x : (aA i)) → (aB i) x) :=
  rep_readType ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB)

def deval {A : Obj.{u}} {B : Arr A (fixed (Type v))} (f : DArr B) (x : A) : B x :=
  Prog.read ((ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × ((x : ρ.1.2) → ρ.2 x))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.2 ρ.2) (fun ρ => ρ.1.2 ρ.2) (push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) f) x) (B x) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_arr hA (rep_std j (Type v))).exists_rep B
    obtain ⟨r2, af, hf⟩ := (rep_darr (hA.reidx r1) hB).exists_rep f
    obtain ⟨r3, ax, hx⟩ := (((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A _ x _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) _ f _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hf.reidx r3)) hx) (rep_ieval (((hA.reidx r1).reidx r2).reidx r3) (rep_std r3.stage (Type v)) ((hB.reidx r2).reidx r3) hx))

set_option maxHeartbeats 1500000 in
theorem rep_deval {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Arr A (fixed (Type v))} {aB : (i : Sample) → (aA i) → Type v} (hB : Rep j B aB)
    {f : DArr B} {af : (i : Sample) → (x : (aA i)) → (aB i) x} (hf : Rep j f af)
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax) :
    Rep j (deval f x) (fun i => (af i) (ax i)) :=
  rep_read ((ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × ((x : ρ.1.2) → ρ.2 x))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.2 ρ.2) (fun ρ => ρ.1.2 ρ.2) (push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A (push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) f) x) (B x) _ _ (models_push ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A _ x _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) _ f _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Type v) (Arr A (fixed (Type v))) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB) hf) hx)

instance {A : Obj.{u}} {B : Arr A (fixed (Type v))} : CoeFun (DArr B) (fun _ => ∀ x, B x) := ⟨deval⟩

theorem darr_ext {A : Obj.{u}} {B : Arr A (fixed (Type v))} {f g : DArr B} :
    (∀ x, f x = g x) → f=g := by
  intro h
  obtain ⟨j,a,ha⟩ := exists_rep_hy A
  obtain ⟨t,b,hb⟩ := (rep_arr ha (rep_std j (Type v))).exists_rep B
  obtain ⟨r,F,hf⟩ := (rep_darr (ha.reidx t) hb).exists_rep f
  obtain ⟨s,G,hg⟩ := ((rep_darr (ha.reidx t) hb).reidx r).exists_rep g
  have ha' := ((ha.reidx t).reidx r).reidx s
  have hb' := (hb.reidx r).reidx s
  apply ((hf.reidx s).eq_iff hg).mpr
  have e := tr_all A _ (fun x => f x = g x) (fun i x => F (s i) x = G i x) ha' (by
    intro x r' y hy
    exact (rep_deval (ha'.reidx r') (hb'.reidx r') ((hf.reidx s).reidx r') hy).eq_iff
      (rep_deval (ha'.reidx r') (hb'.reidx r') (hg.reidx r') hy))
  exact (e.mp h).mono fun _ hx => funext hx

instance (α : Type u) [Nonempty α] : Nonempty (Hy α) := ⟨std (Classical.arbitrary α)⟩

def itransport (A B : Obj.{u}) (h : A=B) (x : A) : B :=
  Prog.read ((ρ : { ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) // ρ.1.2 = ρ.2 }) × (ρ.1.1.2)) (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) (push { ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) // ρ.1.2 = ρ.2 } (fun ρ => ρ.1.1.2) A (assumeProof ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) (fun ρ => ρ.1.2 = ρ.2) (A = B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type u) (fixed (Type u)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) h) x) B (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, aB, hB⟩ := (rep_std j (Type u)).exists_rep B
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually (((hA.reidx r1).eq_iff hB).mp h)
    obtain ⟨r3, ax, hx⟩ := (((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push { ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) // ρ.1.2 = ρ.2 } (fun ρ => ρ.1.1.2) A _ x _ _ (models_assumeProof ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) (fun ρ => ρ.1.2 = ρ.2) (A = B) _ h _ (fun i => ah (r3 i)) (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type u) (fixed (Type u)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3))) hx) ((hB.reidx r2).reidx r3))

set_option maxHeartbeats 1500000 in
theorem rep_itransport {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {B : Obj.{u}} {aB : (i : Sample) → Type u} (hB : Rep j B aB)
    (h : A = B) (ah : ∀ i, (aA i) = (aB i))
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax) :
    Rep j (itransport A B h x) (fun i => cast (ah i) (ax i)) :=
  rep_read ((ρ : { ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) // ρ.1.2 = ρ.2 }) × (ρ.1.1.2)) (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) (push { ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) // ρ.1.2 = ρ.2 } (fun ρ => ρ.1.1.2) A (assumeProof ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) (fun ρ => ρ.1.2 = ρ.2) (A = B) (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type u) (fixed (Type u)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) B) h) x) B _ _ (models_push { ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) // ρ.1.2 = ρ.2 } (fun ρ => ρ.1.1.2) A _ x _ _ (models_assumeProof ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type u)) (fun ρ => ρ.1.2 = ρ.2) (A = B) _ h _ ah (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Type u) (fixed (Type u)) _ B _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hB)) hx)

theorem itransport_eq (A B : Obj.{u}) (h : A=B) (x : A) : itransport A B h x = (h ▸ x : B) := by
  subst B
  change itransport A A rfl x = x
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ax, hx⟩ := hA.exists_rep x
  exact ((rep_itransport (hA.reidx r1) (hA.reidx r1) rfl (fun i => rfl) hx).eq_iff hx).mpr (Eventually.of_forall fun _ => rfl)

open Classical

def icond {A : Obj.{u}} (p : Hy Prop) (x y : A) : A :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop))) × (ρ.1.2))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.1.2) (fun ρ => if ρ.1.1.2 then ρ.1.2 else ρ.2) (push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop))) × (ρ.1.2)) (fun ρ => ρ.1.1.2) A (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop)) (fun ρ => ρ.1.2) A (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Prop) (fixed Prop) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) x) y) A (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, ap, hp⟩ := (rep_std j Prop).exists_rep p
    obtain ⟨r2, ax, hx⟩ := ((hA.reidx r1)).exists_rep x
    obtain ⟨r3, ay, hy⟩ := (((hA.reidx r1).reidx r2)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop))) × (ρ.1.2)) (fun ρ => ρ.1.1.2) A _ y _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop)) (fun ρ => ρ.1.2) A _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Prop) (fixed Prop) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hp.reidx r2).reidx r3)) (hx.reidx r3)) hy) (((hA.reidx r1).reidx r2).reidx r3))

set_option maxHeartbeats 1500000 in
theorem rep_icond {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {p : Hy Prop} {ap : (i : Sample) → Prop} (hp : Rep j p ap)
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax)
    {y : A} {ay : (i : Sample) → (aA i)} (hy : Rep j y ay) :
    Rep j (icond p x y) (fun i => if (ap i) then (ax i) else (ay i)) :=
  rep_read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop))) × (ρ.1.2))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.1.2) (fun ρ => if ρ.1.1.2 then ρ.1.2 else ρ.2) (push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop))) × (ρ.1.2)) (fun ρ => ρ.1.1.2) A (push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop)) (fun ρ => ρ.1.2) A (push ((_ : PUnit.{1}) × (Type u)) (fun _ => Prop) (fixed Prop) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) p) x) y) A _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop))) × (ρ.1.2)) (fun ρ => ρ.1.1.2) A _ y _ _ (models_push ((_ : ((_ : PUnit.{1}) × (Type u))) × (Prop)) (fun ρ => ρ.1.2) A _ x _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun _ => Prop) (fixed Prop) _ p _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hp) hx) hy)

theorem ite_internal {A : Obj} (p : Prop) [Decidable p] (x y : A) :
    (if p then x else y) = icond (truthData p) x y := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ax, hx⟩ := hA.exists_rep x
  obtain ⟨r2, ay, hy⟩ := ((hA.reidx r1)).exists_rep y
  have e := rep_icond ((hA.reidx r1).reidx r2) (rep_std r2.stage p) (hx.reidx r2) hy
  change (if p then x else y) = icond (std p) x y
  by_cases hp : p
  · rw [if_pos hp]
    exact ((hx.reidx r2).eq_iff e).mpr (Eventually.of_forall fun i => (if_pos hp).symm)
  · rw [if_neg hp]
    exact (hy.eq_iff e).mpr (Eventually.of_forall fun i => (if_neg hp).symm)

def idx : fixed ℕ := germ .first Sample.idx

def atIndex (p : ℕ → Prop) (n : fixed ℕ) : Prop :=
  readProp ((_ : PUnit.{1}) × (ℕ)) (fun ρ => p ρ.2) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n)

theorem atIndex_idx (p : ℕ → Prop) : atIndex p idx ↔ ∀ᶠ i in full, p i.idx := by
  have h : Rep .first idx Sample.idx := rep_germ _ _
  exact tr_readProp _ (fun ρ : (_ : PUnit.{1}) × ℕ => p ρ.2) _ _
    (models_push _ (fun _ => ℕ) (fixed ℕ) _ idx _ _ models_empty h)

def horizonN : fixed ℕ :=
  Prog.read ((_ : PUnit.{1}) × (ℕ)) (fun _ => ℕ) (fun ρ => max ρ.2 (horizonCount ρ.2)) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty idx) (fixed ℕ) (by
    obtain ⟨j, aidx, hidx⟩ := exists_rep_hy idx
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ idx _ _ (models_empty (j := j)) hidx) (rep_std j ℕ))

def underN (δ b : fixed ℕ) (n : ℕ) : Prop :=
  readProp ((_ : ((_ : PUnit.{1}) × (ℕ))) × (ℕ)) (fun ρ => ρ.1.2 ≤ ρ.2 ^ n) (push ((_ : PUnit.{1}) × (ℕ)) (fun _ => ℕ) (fixed ℕ) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty b) δ)

class Testable (A : Obj) : Prop where
  finite : HFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

structure Probe where
  obj : Obj.{3}
  test : Testable obj

instance : Coe Probe Obj := ⟨Probe.obj⟩
instance : CoeSort Probe (Type 3) := ⟨fun I => I.obj.El⟩
instance Probe.testInst (I : Probe) : Testable I.obj := I.test

end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
def IsInternal {A : Obj.{u}} {B : Obj.{v}} (f : A → B) : Prop :=
  ∃ g : Arr A B, f = g

theorem isInternal_arr {A : Obj.{u}} {B : Obj.{v}} (f : Arr A B) :
    IsInternal (fun i => f i) := ⟨f,rfl⟩

structure Space where
  Carrier : Type u
  plot {I : Probe} : (I → Carrier) → Prop
  empty {I : Probe} (h : ¬Nonempty I) (x : I → Carrier) : plot x
  reindex {I J : Probe} {x : I → Carrier} (h : plot x)
    (r : Arr J I) : plot (fun j => x (r j))
  patch {I : Probe} (p : IPred I) {x y z : I → Carrier}
    (hx : plot x) (hy : plot y)
    (hl : ∀ i, i ∈ p → z i = x i)
    (hr : ∀ i, i ∉ p → z i = y i) : plot z

instance : CoeSort Space (Type u) := ⟨Space.Carrier⟩

theorem switch_exists {A : Obj.{u}} {B : Obj.{v}} (p : IPred A) (f g : Arr A B) :
    ∃ h : Arr A B, (∀ i, i ∈ p → h i = f i) ∧ (∀ i, i ∉ p → h i = g i) := by
  classical
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy A B
  obtain ⟨r,P,hp⟩ := (rep_arr ha (rep_std j Prop)).exists_rep p
  obtain ⟨s,F,hf⟩ := ((rep_arr ha hb).reidx r).exists_rep f
  obtain ⟨t,G,hg⟩ := (((rep_arr ha hb).reidx r).reidx s).exists_rep g
  have hA := ((ha.reidx r).reidx s).reidx t
  have hB := ((hb.reidx r).reidx s).reidx t
  have hP := (hp.reidx s).reidx t
  obtain ⟨h,hh⟩ := (rep_arr hA hB).exists_represented
    (fun k i => if P (s (t k)) i then F (t k) i else G k i)
  refine ⟨h,?_,?_⟩
  · intro i hi
    obtain ⟨q,y,hy⟩ := hA.exists_rep i
    have hq := rep_truth (rep_ieval (hA.reidx q) (rep_std q.stage Prop) (hP.reidx q) hy)
    apply ((rep_ieval (hA.reidx q) (hB.reidx q) (hh.reidx q) hy).eq_iff
      (rep_ieval (hA.reidx q) (hB.reidx q) ((hf.reidx t).reidx q) hy)).mpr
    exact (hq.mp hi).mono fun k e => if_pos e
  · intro i hi
    obtain ⟨q,y,hy⟩ := hA.exists_rep i
    have hq := rep_truth (rep_ieval (hA.reidx q) (rep_std q.stage Prop) (hP.reidx q) hy)
    apply ((rep_ieval (hA.reidx q) (hB.reidx q) (hh.reidx q) hy).eq_iff
      (rep_ieval (hA.reidx q) (hB.reidx q) (hg.reidx q) hy)).mpr
    exact ((tr_not _ _ hq).mp hi).mono fun k e => if_neg e

theorem Space.locality (S : Space) {I : Probe} (p : IPred I)
    {x : I → S}
    (yes : ∀ r : Arr I I, (∀ i, r i ∈ p) → S.plot (fun i => x (r i)))
    (no : ∀ r : Arr I I, (∀ i, r i ∉ p) → S.plot (fun i => x (r i))) :
    S.plot x := by
  by_cases h : ∀ i, i ∈ p
  · simpa using yes (iid I) (fun _ => h _)
  by_cases g : ∀ i, i ∉ p
  · simpa using no (iid I) (fun _ => g _)

  classical
  obtain ⟨a,ha⟩ := not_forall.mp h
  obtain ⟨b,hb⟩ := not_forall.mp g
  have hb' := not_not.mp hb
  obtain ⟨ry,hy,ey⟩ := switch_exists p (iid I) (iconst I b)
  obtain ⟨rn,hn,en⟩ := switch_exists p (iconst I a) (iid I)
  apply S.patch p (yes ry ?_) (no rn ?_)
  · intro i hi
    rw [hy i hi, iid_apply]
  · intro i hi
    rw [en i hi, iid_apply]
  · intro i
    by_cases hi : i ∈ p
    · rwa [hy i hi, iid_apply]
    · simpa only [ey i hi, iconst_apply] using hb'
  · intro i
    by_cases hi : i ∈ p
    · simpa only [hn i hi, iconst_apply] using ha
    · rwa [en i hi, iid_apply]

class Law (α : Sort u) (S : outParam Space.{v}) where
  code : α → S

def Plot {I : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop := S.plot (fun i => Law.code (x i))

def Legal {α : Sort u} {S : Space.{v}} [Law α S] (x : α) : Prop :=
  ∀ (I : Probe), Plot (fun _ : I => x)

class AllLegal (α : Sort u) {S : Space.{v}} [Law α S] : Prop where
  legal_all : ∀ x : α, Legal x

export AllLegal (legal_all)

theorem Legal.plot {α : Sort u} {S : Space} [Law α S] {x : α} (h : Legal x)
    {I : Probe} : Plot (fun _ : I => x) := h I

section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]

theorem Plot.reindex {x : ∀ i, α i} (hx : Plot x) {J : Probe} (r : Arr J I) :
    Plot (fun j => x (r j)) := S.reindex hx r

theorem Plot.legal {x : ∀ i, α i} (hx : Plot x) (i : I) : Legal (x i) := by
  intro J
  have h := S.reindex hx (iconst J i)
  have eq : (fun j : J => Law.code (x (iconst J i j))) =
      fun _ => Law.code (x i) :=
    funext fun j => congrArg (fun k => Law.code (x k)) (iconst_apply ..)
  exact (congrArg S.plot eq).mp h

theorem plot_locality (p : IPred I) {x : ∀ i, α i}
    (yes : ∀ r : Arr I I, (∀ i, r i ∈ p) → Plot (fun i => x (r i)))
    (no : ∀ r : Arr I I, (∀ i, r i ∉ p) → Plot (fun i => x (r i))) :
    Plot x :=
  S.locality p (x := fun i => Law.code (x i)) yes no

end

def trivialSpace (α : Type u) : Space where
  Carrier := α
  plot _ := True
  empty _ _ := trivial
  reindex _ _ := trivial
  patch := by intros; trivial

abbrev Law.trivial (α : Sort u) : Law α (trivialSpace Unit) := ⟨fun _ => ()⟩

instance (p : Prop) : Law p (trivialSpace Unit) := Law.trivial p
instance (p : Prop) : AllLegal p := ⟨fun _ _ => trivial⟩

theorem plot_proof {I : Probe} {p : I → Prop} (h : ∀ i, p i) : Plot h := trivial

abbrev Law.pull {α : Sort u} {β : Sort v} {S : Space}
    [Law β S] (f : α → β) : Law α S :=
  ⟨fun x => Law.code (f x)⟩

instance {α : Sort u} {S : Space} [Law α S] (p : α → Prop) :
    Law (Subtype p) S := Law.pull Subtype.val

instance {α : Sort u} {S : Space} [Law α S] [AllLegal α] (p : α → Prop) :
    AllLegal (Subtype p) := ⟨fun x => legal_all x.val⟩

instance {α : Sort u} {S : Space} [Law α S] :
    AllLegal {x : α // Legal x} := ⟨fun x => x.property⟩

def Space.prod (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _,T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r,T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩

instance {α : Type u} {β : Type v} {S : Space} {T : Space} [Law α S] [Law β T] :
    Law (α × β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩

instance {α : Type u} {β : Type v} {S : Space} {T : Space}
    [Law α S] [Law β T] [AllLegal α] [AllLegal β] :
    AllLegal (α × β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (Sigma β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] [AllLegal α] [∀ x, AllLegal (β x)] :
    AllLegal (Sigma β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩

def Space.hom (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S → T → Prop
  plot {I} f :=
    ∀ (J : Probe) (r : Arr J I) (x : J → S) (y : J → T),
      S.plot x → (∀ j, f (r j) (x j) (y j)) → T.plot y
  empty h _ _ r _ _ _ _ := T.empty (fun ⟨j⟩ => h ⟨r j⟩) _
  reindex h r J e x y hx hxy :=
    h J (icomp r e) x y hx (fun j => by rw [icomp_apply]; exact hxy j)
  patch := by
    intro I p f g h hf hg hl hr J r x y hx hxy
    apply T.locality (icomp p r)
    · intro e he
      refine hf J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∈ p := by
        change Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hl _ hy]
      exact hxy _
    · intro e he
      refine hg J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∉ p := by
        change ¬Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hr _ hy]
      exact hxy _

instance {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (∀ x, β x) (S.hom T) :=
  ⟨fun f a b => ∃ x, Law.code x = a ∧ Law.code (f x) = b⟩

section
variable {I : Probe} {α : I → Sort u} {β : ∀ i, α i → Type v}
variable {S : Space} {T : Space}
variable [∀ i, Law (α i) S] [∀ i x, Law (β i x) T]

theorem plot_fun {f : ∀ i x, β i x}
    (h : ∀ (J : Probe) (r : Arr J I) (x : ∀ j, α (r j)), Plot x →
      Plot (fun j => f (r j) (x j))) :
    Plot f := by
  intro J r a b ha hab
  change ∀ j, ∃ x, Law.code x = a j ∧ Law.code (f (r j) x) = b j at hab
  have hs : ∃ x : ∀ j, α (r j), (∀ j, Law.code (x j) = a j) ∧
      (∀ j, Law.code (f (r j) (x j)) = b j) := by

    choose x hx hy using hab
    exact ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := hs
  rw [← funext hx] at ha
  rw [← funext hy]
  exact h J r x ha

theorem Plot.app {f : ∀ i x, β i x} (hf : Plot f) {x : ∀ i, α i} (hx : Plot x) :
    Plot (fun i => f i (x i)) :=
  hf I (iid I) _ _ hx (by
    intro i
    rw [iid_apply]
    exact ⟨_,rfl,rfl⟩)

end

section
variable {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
variable [Law α S] [∀ x, Law (β x) T]

theorem legal_fun {f : ∀ x, β x}
    (h : ∀ (I : Probe) (x : I → α), Plot x → Plot (fun i => f (x i))) :
    Legal f :=
  fun _ => plot_fun (fun J _ => h J)

theorem Legal.app {f : ∀ x, β x} (hf : Legal f) {x : α} (hx : Legal x) :
    Legal (f x) :=
  fun _ => Plot.app hf.plot hx.plot

theorem Legal.map {f : ∀ x, β x} (hf : Legal f) {I : Probe} {x : I → α} (hx : Plot x) :
    Plot (fun i => f (x i)) :=
  Plot.app hf.plot hx

end

def Space.witness (S : Space.{u}) : Space where
  Carrier := S → Prop
  plot {I} c := ∃ w : I → S, S.plot w ∧ ∀ i, c i (w i)
  empty h _ :=
    ⟨fun i => (h ⟨i⟩).elim, S.empty h _, fun i => (h ⟨i⟩).elim⟩
  reindex h r :=
    let ⟨_,hw,hc⟩ := h
    ⟨_,S.reindex hw r,fun _ => hc _⟩
  patch := by
    classical
    rintro I p x y z ⟨a,ha,hxa⟩ ⟨b,hb,hyb⟩ hl hr
    refine ⟨fun i => if i ∈ p then a i else b i,
      S.patch p ha hb (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), fun i => ?_⟩
    dsimp
    split
    · rename_i h
      rw [hl _ h]
      exact hxa _
    · rename_i h
      rw [hr _ h]
      exact hyb _

abbrev Law.present {α : Sort u} {β : Sort v}
    {S : Space} [Law α S] (R : α → β → Prop) : Law β S.witness :=
  ⟨fun b w => ∃ a, Law.code a = w ∧ R a b⟩

theorem plot_present {I : Probe} {α : I → Sort u} {β : I → Sort v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop) (b : ∀ i, β i) :
    @Plot I β _ (fun i => Law.present (R i)) b ↔
      ∃ a, Plot a ∧ ∀ i, R i (a i) (b i) := by
  constructor
  · rintro ⟨w,hw,h⟩
    change ∀ i, ∃ x, Law.code x = w i ∧ R i x (b i) at h
    choose a ha hab using h
    rw [← funext ha] at hw
    exact ⟨_,hw,hab⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,ha,fun i => ⟨a i,rfl,h i⟩⟩

theorem legal_present {α : Sort u} {β : Sort v} {S : Space} [Law α S]
    {R : α → β → Prop} {a b} (ha : Legal a) (h : R a b) :
    @Legal β _ (Law.present R) b :=
  fun _ => (plot_present (fun _ => R) _).mpr ⟨_,ha.plot,fun _ => h⟩

end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
theorem IsInternal.comp {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}
    {f : B → C} (hf : IsInternal f) {g : A → B} (hg : IsInternal g) :
    IsInternal (fun x => f (g x)) := by
  rcases hf with ⟨f,rfl⟩
  rcases hg with ⟨g,rfl⟩
  exact ⟨icomp f g,funext fun _ => (icomp_apply ..).symm⟩

theorem isInternal_const (A : Obj.{u}) {B : Obj.{v}} (y : B) :
    IsInternal (fun _ : A => y) :=
  ⟨iconst A y, funext fun _ => (iconst_apply ..).symm⟩

def internalSpace (A : Obj.{u}) : Space where
  Carrier := A
  plot := IsInternal
  empty {I} h _ := by
    obtain ⟨f⟩ : Nonempty (Arr I A) := by
      obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy I.obj A
      apply (tr_nonempty _ _ (rep_arr ha hb)).mpr
      exact ((tr_not _ _ (tr_nonempty _ _ ha)).mp h).mono fun k e => ⟨fun i => (e ⟨i⟩).elim⟩
    exact ⟨f,funext fun i => (h ⟨i⟩).elim⟩
  reindex h r := h.comp (isInternal_arr r)

  patch := by
    rintro I p x y z ⟨f,rfl⟩ ⟨g,rfl⟩ hl hr
    obtain ⟨h,hf,hg⟩ := switch_exists p f g
    refine ⟨h,funext fun i => ?_⟩
    by_cases hi : i ∈ p
    · exact (hl i hi).trans (hf i hi).symm
    · exact (hr i hi).trans (hg i hi).symm

abbrev Dyn := fixed GermKit.D


def ibox {A : Obj.{u}} (x : A) : Dyn.{u} :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2)) (fun ρ => GermKit.D.{u}) (fun ρ => GermKit.D.mk ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2) A (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) x) Dyn.{u} (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    obtain ⟨r1, ax, hx⟩ := hA.exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2) A _ x _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := r1.stage)) (hA.reidx r1)) hx) (rep_std r1.stage GermKit.D.{u}))

set_option maxHeartbeats 1500000 in
theorem rep_ibox {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA)
    {x : A} {ax : (i : Sample) → (aA i)} (hx : Rep j x ax) :
    Rep j (ibox x) (fun i => GermKit.D.mk (aA i) (ax i)) :=
  rep_read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2)) (fun ρ => GermKit.D.{u}) (fun ρ => GermKit.D.mk ρ.1.2 ρ.2) (push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2) A (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) x) Dyn.{u} _ _ (models_push ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2) A _ x _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) hx)

def iboxFn (A : Obj.{u}) : Arr A Dyn.{u} :=
  Prog.read ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → GermKit.D.{u}) (fun ρ => GermKit.D.mk ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) (Arr A Dyn.{u}) (by
    obtain ⟨j, aA, hA⟩ := exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA) (rep_arr hA (rep_std j GermKit.D.{u})))

set_option maxHeartbeats 1500000 in
theorem rep_iboxFn {j : Stage}
    {A : Obj.{u}} {aA : (i : Sample) → Type u} (hA : Rep j A aA) :
    Rep j (iboxFn A) (fun i => GermKit.D.mk (aA i)) :=
  rep_read ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → GermKit.D.{u}) (fun ρ => GermKit.D.mk ρ.2) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty A) (Arr A Dyn.{u}) _ _ (models_push PUnit.{1} (fun _ => Type u) (fixed (Type u)) _ A _ _ (models_empty (j := j)) hA)

theorem ibox_inj {A : Obj.{u}} {x y : A} : ibox x = ibox y → x = y := by
  intro e
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ax, hx⟩ := hA.exists_rep x
  obtain ⟨r2, ay, hy⟩ := ((hA.reidx r1)).exists_rep y
  apply ((hx.reidx r2).eq_iff hy).mpr
  exact (((rep_ibox ((hA.reidx r1).reidx r2) (hx.reidx r2)).eq_iff (rep_ibox ((hA.reidx r1).reidx r2) hy)).mp e).mono fun _ h => GermKit.dyn_inj h

theorem ibox_apply {A : Obj.{u}} (x : A) : ibox x = iboxFn A x := by
  obtain ⟨j, aA, hA⟩ := exists_rep_hy A
  obtain ⟨r1, ax, hx⟩ := hA.exists_rep x
  exact ((rep_ibox (hA.reidx r1) hx).eq_iff (rep_ieval (hA.reidx r1) (rep_std r1.stage GermKit.D.{u}) (rep_iboxFn (hA.reidx r1)) hx)).mpr (Eventually.of_forall fun _ => rfl)

theorem unbox_arr {A : Obj.{u}} {B : Obj.{v}} (g : Arr A Dyn.{v})
    (h : ∀ i, ∃ y : B, ibox y = g i) :
    ∃ f : Arr A B, ∀ i, ibox (f i) = g i := by
  obtain ⟨j,α,β,hα,hβ⟩ := pair_rep_hy A B
  obtain ⟨r,G,hg⟩ := (rep_arr hα (rep_std j GermKit.D.{v})).exists_rep g
  have ha := hα.reidx r
  have hb := hβ.reidx r
  have ht := tr_all A _ (fun i => ∃ y : B, ibox y = g i)
      (fun k x => ∃ y : β (r k), GermKit.D.mk _ y = G k x) ha (by
    intro i t x hx
    have hi := hb.reidx t
    apply tr_ex _ _ _ _ hi
    intro y s Y hy
    exact (rep_ibox (hi.reidx s) hy).eq_iff
      (rep_ieval ((ha.reidx t).reidx s) (rep_std s.stage GermKit.D.{v})
        ((hg.reidx t).reidx s) (hx.reidx s)))
  obtain ⟨t,_,ht'⟩ := reindex_of_eventually (ht.mp h)
  choose F hF using ht'
  obtain ⟨f,hf⟩ := (rep_arr (ha.reidx t) (hb.reidx t)).exists_represented F
  refine ⟨f,fun i => ?_⟩
  obtain ⟨s,x,hx⟩ := (ha.reidx t).exists_rep i
  have hs := (ha.reidx t).reidx s
  have hs' := (hb.reidx t).reidx s
  apply ((rep_ibox hs' (rep_ieval hs hs' (hf.reidx s) hx)).eq_iff
    (rep_ieval hs (rep_std s.stage GermKit.D.{v}) ((hg.reidx t).reidx s) hx)).mpr
  exact Eventually.of_forall fun k => hF (s k) (x k)

theorem unbox_dep {A : Obj.{u}} {B : Arr A (fixed (Type v))} (g : Arr A Dyn.{v})
    (h : ∀ i, ∃ y : B i, ibox y = g i) :
    ∃ f : DArr B, ∀ i, ibox (f i) = g i := by
  obtain ⟨j,α,hα⟩ := exists_rep_hy A
  obtain ⟨q,β,hβ⟩ := (rep_arr hα (rep_std j (Type v))).exists_rep B
  obtain ⟨r,G,hg⟩ := (rep_arr (hα.reidx q) (rep_std q.stage GermKit.D.{v})).exists_rep g
  have ha := (hα.reidx q).reidx r
  have hb := hβ.reidx r
  have ht := tr_all A _ (fun i => ∃ y : B i, ibox y = g i)
      (fun k x => ∃ y : β (r k) x, GermKit.D.mk _ y = G k x) ha (by
    intro i t x hx
    have hi := rep_ieval (ha.reidx t) (rep_std t.stage (Type v)) (hb.reidx t) hx
    apply tr_ex _ _ _ _ hi
    intro y s Y hy
    exact (rep_ibox (hi.reidx s) hy).eq_iff
      (rep_ieval ((ha.reidx t).reidx s) (rep_std s.stage GermKit.D.{v})
        ((hg.reidx t).reidx s) (hx.reidx s)))
  obtain ⟨t,_,ht'⟩ := reindex_of_eventually (ht.mp h)
  choose F hF using ht'
  obtain ⟨f,hf⟩ := (rep_darr (ha.reidx t) (hb.reidx t)).exists_represented F
  refine ⟨f,fun i => ?_⟩
  obtain ⟨s,x,hx⟩ := (ha.reidx t).exists_rep i
  have hs := (ha.reidx t).reidx s
  have hs' := (hb.reidx t).reidx s
  apply ((rep_ibox (rep_ieval hs (rep_std s.stage (Type v)) hs' hx) (rep_deval hs hs' (hf.reidx s) hx)).eq_iff
    (rep_ieval hs (rep_std s.stage GermKit.D.{v}) ((hg.reidx t).reidx s) hx)).mpr
  exact Eventually.of_forall fun k => hF (s k) (x k)

instance (A : Obj.{u}) : Law A (internalSpace Dyn.{u}) := ⟨ibox⟩

instance (A : Obj) : AllLegal A :=
  ⟨fun x I => isInternal_const I (ibox x)⟩

theorem plot_internal {I : Probe} {A : Obj.{u}} (x : I → A) :
    Plot x ↔ IsInternal x := by
  change IsInternal (fun i => ibox (x i)) ↔ _
  constructor
  · rintro ⟨g,hg⟩
    have h : ∀ i, ∃ a : A, ibox a = g i := fun i => ⟨x i,congrFun hg i⟩
    obtain ⟨f,hf⟩ : ∃ f : Arr I A, ∀ i, ibox (f i) = g i := by
      exact unbox_arr g h
    exact ⟨f,funext fun i => ibox_inj ((congrFun hg i).trans (hf i).symm)⟩
  · intro h
    apply IsInternal.comp _ h
    exact ⟨iboxFn A,funext fun x => ibox_apply x⟩

theorem Plot.internal {I : Probe} {A : Obj.{u}} {x : I → A}
    (h : Plot x) : IsInternal x :=
  (plot_internal x).mp h

theorem plot_arr {I : Probe} {A : Obj.{u}} (x : Arr I A) :
    Plot (fun i => x i) :=
  (plot_internal _).mpr (isInternal_arr x)

theorem plot_id (I : Probe) : Plot (fun i : I => i) :=
  (plot_internal _).mpr ⟨iid I, funext fun _ => (iid_apply ..).symm⟩

theorem IsInternal.legal {A : Obj.{u}} {B : Obj.{v}} {f : A → B}
    (hf : IsInternal f) : Legal f :=
  legal_fun fun _ _ hx => (plot_internal _).mpr (hf.comp hx.internal)

theorem plot_iff_legal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} : Plot x ↔ Legal x := by
  constructor
  · intro h
    apply legal_fun
    intro J r hr
    obtain ⟨r,rfl⟩ := hr.internal
    exact h.reindex r
  · exact fun h => h.map (plot_id I)

theorem Plot.asLegal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (h : Plot x) : Legal x :=
  plot_iff_legal.mp h

theorem Testable.exists_retract {A : Obj} [h : Testable A] :
    ∃ (I : Probe) (r : Arr I A) (s : Arr A I), ∀ a, r (s a) = a := by
  obtain ⟨ha,h⟩ := h
  obtain ⟨I,fin,eq,b⟩ : ∃ I : Obj.{3}, HFinite I ∧ hcard I = hcard A ∧
      ∃ (r : Arr I A) (s : Arr A I), ∀ a, r (s a) = a := by
    obtain ⟨j,a,hA⟩ := exists_rep_hy A
    obtain ⟨r,_,hr⟩ := reindex_of_eventually ((rep_finite hA).mp ha.out)
    letI : ∀ i, Finite (a (r i)) := hr
    letI : ∀ i, Fintype (a (r i)) := fun i => Fintype.ofFinite _
    let T := fun i => ULift.{3} (Fin (Fintype.card (a (r i))))
    let e : ∀ i, a (r i) ≃ T i := fun i => (Fintype.equivFin _).trans Equiv.ulift.symm
    let I : Obj.{3} := germ r.stage T
    have hi : Rep r.stage I T := rep_germ _ _
    have hA' := hA.reidx r
    have hf : HFinite I := ⟨(rep_finite hi).mpr (Eventually.of_forall fun i => inferInstanceAs (Finite (T i)))⟩
    have hc := ((rep_hcard hi).eq_iff (rep_hcard hA')).mpr
      (Eventually.of_forall fun i => Nat.card_congr (e i).symm)
    obtain ⟨f,hf'⟩ := (rep_arr hi hA').exists_represented (fun i => (e i).symm)
    obtain ⟨g,hg'⟩ := (rep_arr hA' hi).exists_represented (fun i => e i)
    refine ⟨I,hf,hc,f,g,fun x => ?_⟩
    obtain ⟨t,y,hy⟩ := hA'.exists_rep x
    apply ((rep_ieval (hi.reidx t) (hA'.reidx t) (hf'.reidx t)
      (rep_ieval (hA'.reidx t) (hi.reidx t) (hg'.reidx t) hy)).eq_iff hy).mpr
    exact Eventually.of_forall fun i => (e (t i)).left_inv (y i)
  exact ⟨⟨I,fin,eq ▸ h⟩,b⟩

theorem Legal.internal {A : Obj.{u}} {B : Obj.{v}} [Testable A] {f : A → B}
    (h : Legal f) : IsInternal f := by
  obtain ⟨I,r,s,e⟩ := Testable.exists_retract (A := A)
  have := (h.map (plot_arr r)).internal.comp (isInternal_arr s)
  simpa [e] using this

instance : Law Prop (internalSpace (fixed Prop)) := ⟨std⟩

instance : AllLegal Prop := ⟨fun p I => isInternal_const I (std p)⟩

def IsPredicate {A : Obj} (p : A → Prop) : Prop :=
  ∃ q : IPred A, ∀ a, p a ↔ a ∈ q

theorem predicate_iff {A : Obj} (p : A → Prop) :
    IsPredicate p ↔ IsInternal (fun a => std (p a)) := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,funext fun a => truth_ext ((truth_std _).trans (h a))⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun a => (truth_std _).symm.trans
      (iff_of_eq (congrArg Truth (congrFun h a)))⟩

theorem plot_prop {I : Probe} (p : I → Prop) :
    Plot p ↔ IsPredicate p :=
  (predicate_iff p).symm

theorem legal_std_prop : Legal (fun p : Prop => std p) :=
  legal_fun fun _ _ h => (plot_internal _).mpr h

theorem legal_truth : Legal Truth :=
  legal_fun fun _ x h =>
    show IsInternal (fun i => std (Truth (x i))) from by simpa using h.internal

theorem Legal.predicate {A : Obj} [Testable A] {p : A → Prop} (h : Legal p) :
    IsPredicate p :=
  (predicate_iff p).mpr <| Legal.internal <|
    legal_fun fun _ _ hx => legal_std_prop.map (h.map hx)

theorem IsPredicate.legal {A : Obj} {p : A → Prop} (h : IsPredicate p) : Legal p :=
  legal_fun fun _ _ hx => ((predicate_iff p).mp h).comp hx.internal

theorem plot_ibox {I : Probe} {A : I → Obj} {x : ∀ i, A i} (h : Plot x) :
    Plot (fun i => ibox (x i)) :=
  (plot_internal _).mpr h

theorem Legal.dinternal {A : Obj.{u}} [Testable A] {B : Arr A (fixed (Type v))}
    {x : ∀ a, B a} (h : Legal x) :
    ∃ g : DArr B, x = g := by
  have hx : Legal (fun a => ibox (x a)) :=
    legal_fun fun _ _ hr => plot_ibox (h.map hr)
  obtain ⟨f,hf⟩ := hx.internal
  have t : ∀ a, ∃ y : B a, ibox y = f a := fun a => ⟨x a,congrFun hf a⟩
  obtain ⟨g,hg⟩ : ∃ g : DArr B, ∀ a, ibox (g a) = f a := by
    exact unbox_dep f t
  exact ⟨g,funext fun a => ibox_inj ((congrFun hf a).trans (hg a).symm)⟩

theorem legal_auto {α : Sort u} {S : Space} [Law α S] [AllLegal α]
    (x : α) : Legal x := legal_all x

end OAI.NumberTheory.RankCircuits.NSA
end

namespace OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {K : Type*} [Field K] [LinearOrder K]

def Much (g x y : K) : Prop := ¬ OAI.NumberTheory.RankCircuits.Growth.Grow g y x

def AlmostLE (g x y : K) : Prop := Much g (max (x - y) 0) 1

def AlmostEq (g x y : K) : Prop := Much g (x - y) 1

theorem much_eq (g x y : K) : Much g x y = OAI.NumberTheory.RankCircuits.Growth.Much g x y := rfl
theorem almostLE_eq (g x y : K) : AlmostLE g x y = OAI.NumberTheory.RankCircuits.Growth.AlmostLE g x y := rfl
theorem almostEq_eq (g x y : K) : AlmostEq g x y = OAI.NumberTheory.RankCircuits.Growth.AlmostEq g x y := rfl

end OAI_S2Pin.NumberTheory.RankCircuits.Growth
