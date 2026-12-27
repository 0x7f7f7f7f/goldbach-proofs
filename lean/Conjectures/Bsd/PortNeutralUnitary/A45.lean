import Conjectures.Bsd.PortNeutralUnitary.A44

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Split.Motion.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
open Sheet Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {ι : Type} {V : Venue C ι} {X Y : C.Ob}
namespace Shift
variable (r : V.Shift)

def pairs : Set (V.obj.End × V.obj.End) :=
  {s | ∃ (X : C.Ob) (x : V.Patch X) (a : X.End), (x.incl.op a, (r.move x).incl.op a) = s}

def Rel (u v : V.obj.End) : Prop := (u, v) ∈ closure r.pairs

theorem closed : IsClosed {s : V.obj.End × V.obj.End | r.Rel s.1 s.2} := isClosed_closure

theorem cylinder (x : V.Patch X) (a : X.End) :
    r.Rel (x.incl.op a) ((r.move x).incl.op a) :=
  subset_closure ⟨_, x, a, rfl⟩

theorem zero : r.Rel 0 0 := by simpa using r.cylinder (V.ofSet ∅ rfl) 0

theorem one : r.Rel 1 1 := by simpa using r.cylinder (V.ofSet ∅ rfl) 1
variable {r} {u v f g : V.obj.End}

private theorem extend₂ (hu : r.Rel u v) (hf : r.Rel f g)
    (P : (V.obj.End × V.obj.End) → (V.obj.End × V.obj.End) → Prop)
    (h : IsClosed {s : _ × _ | P s.1 s.2})
    (cyl : ∀ (X : C.Ob) (x : V.Patch X) (a b : X.End),
      P (x.incl.op a, (r.move x).incl.op a) (x.incl.op b, (r.move x).incl.op b)) :
    P (u, v) (f, g) := by
  suffices r.pairs ×ˢ r.pairs ⊆ {s | P s.1 s.2} by
    apply closure_minimal this h (a := ((u, v), (f, g)))
    rw [closure_prod_eq]
    exact ⟨hu, hf⟩
  rintro ⟨s, t⟩ ⟨⟨X, x, a, hx⟩, ⟨Y, y, b, hy⟩⟩
  change P s t
  let z := V.ofSet (x.set ∪ y.set) rfl
  obtain ⟨c, h₁, h₂⟩ := r.compatible (x := x) (z := z) Finset.subset_union_left
  obtain ⟨d, h₃, h₄⟩ := r.compatible (x := y) (z := z) Finset.subset_union_right
  simp only at hx hy
  rw [← hx, ← hy, ← h₁, ← h₂, ← h₃, ← h₄]
  simp only [Slot.comp_op]
  exact cyl ..

theorem Rel.sub (h : r.Rel u v) (k : r.Rel f g) : r.Rel (u - f) (v - g) :=
  extend₂ h k (fun s t => r.Rel (s.1 - t.1) (s.2 - t.2))
    (r.closed.preimage ((continuous_fst.sub continuous_snd)))
    (fun _ x a b => by simpa using r.cylinder x (a - b))

theorem Rel.mul (h : r.Rel u v) (k : r.Rel f g) : r.Rel (u * f) (v * g) :=
  extend₂ h k (fun s t => r.Rel (s.1 * t.1) (s.2 * t.2))
    (r.closed.preimage (continuous_fst.mul continuous_snd))
    (fun _ x a b => by simpa using r.cylinder x (a * b))
variable [C.ProductLength]

theorem Rel.dist_eq (h : r.Rel u v) (k : r.Rel f g) : dist u f = dist v g :=
  extend₂ h k (fun s t => dist s.1 t.1 = dist s.2 t.2)
    (isClosed_eq (by fun_prop) (by fun_prop))
    (fun _ _ _ _ => by simp only [Slot.dist_op])
variable [C.Ranked]

theorem Rel.rr_eq (h : r.Rel u v) : rr u = rr v := by
  simpa [Hom.dist_eq, Hom.rr_eq] using h.dist_eq r.zero

theorem Rel.uniq (h : r.Rel u v) (k : r.Rel u g) : v = g :=
  dist_eq_zero.mp (by rw [← h.dist_eq k, dist_self])
end Shift
variable [C.ProductLength] [C.Complete] [Splitting C]

theorem approx_descent {x : V.Patch X} {y z : V.Patch Y}
    (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) {A : C.Cut} (ha : A ≤ (X * Y).full) :
    ∃ B, dist (((Venue.Patch.join (x) (y) (by exact d))).incl.cut A) (x.incl.cut B) ≤
      dist (((Venue.Patch.join (x) (y) (by exact d))).incl.cut A) (((Venue.Patch.join (x) (z) (by exact e))).incl.cut A) := by
  obtain ⟨B, hb, g⟩ := Splitting.descent ha
  use B
  have g' : dist A ((Slot.right X Y).cut B) * Y.rk ≤
      dist ((Slot.right (X * Y) Y).cut A) ((Slot.mid X Y Y).cut A) := by
    rwa [Slot.right_cut _ hb, Slot.mid, Slot.comp_cut, Slot.right_cut _ ha]
  have hy := y.incl.pos V.pos
  have hscale : V.obj.rk / (X * Y).rk = Y.rk * (V.obj.rk / (X * Y * Y).rk) := by
    rw [rk_mul (X * Y)]
    field_simp
  (focus (rewrite [← Patch.right d, Slot.comp_cut, Slot.dist_cut, hscale, ← Patch.right (show (Venue.Patch.Apart (((Venue.Patch.join (x) (y) (by exact d)))) (z)) by exact (Patch.apart_join_left d).mpr ⟨e, f⟩), ← Patch.mid d e f, Slot.comp_cut, Slot.comp_cut, Slot.dist_cut, ← mul_assoc]; rotate_left; exact Slot.cut_le_full (Slot.right (X * Y) Y) A; exact Slot.cut_le_full (Slot.mid X Y Y) A; exact ha; exact Slot.cut_le_full (Slot.right X Y) B; try with_reducible rfl))
  exact mul_le_mul_of_nonneg_right g' (div_nonneg V.pos.le (Ob.rk_nonneg _))

theorem fixed_im (x : V.Patch X) (a : V.obj.End)
    (mobile : ∀ s : Finset ι, Disjoint x.set s →
      ∃ r : V.Shift, r.move x = x ∧ Disjoint s (s.map r.f) ∧ r.Rel a a) :
    a.arr.im ∈ Set.range x.incl.cut := by
  rw [← (x.incl.isClosed_range_cut V.pos).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have cont : Continuous fun f : V.obj.End => f.arr.im := Sheet.Arr.continuous_im.comp Sheet.Ob.Hom.continuous_arr
  obtain ⟨δ, hd, bound⟩ := Metric.continuous_iff.mp cont a (ε / 3) (by positivity)
  obtain ⟨r₀, -, -, h₀⟩ := mobile ∅ (by simp)
  obtain ⟨_, ⟨Z, z, b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp h₀ δ hd
  let y := V.ofSet (z.set \ x.set) rfl
  have d : (Venue.Patch.Apart (x) (y)) := Finset.disjoint_sdiff
  obtain ⟨s, e, -⟩ := r₀.compatible (x := z) (z := (Venue.Patch.join (x) (y) (by exact d))) (by
    change z.set ⊆ x.set ∪ (z.set \ x.set)
    intro i hi; simp [hi])
  have small : dist (((Venue.Patch.join (x) (y) (by exact d))).incl.op (s.op b)) a < δ := by
    rw [dist_comm, ← Slot.comp_op, e]
    rw [Prod.dist_eq] at hb
    exact (max_lt_iff.mp hb).1
  obtain ⟨r, hx, hy, ha⟩ := mobile y.set d
  have d' : (Venue.Patch.Apart (x) (r.move y)) := by simpa only [hx] using r.apart d
  have small' : dist (((Venue.Patch.join (x) (r.move y) (by exact d'))).incl.op (s.op b)) a < δ := by
    rw [(r.cylinder _ _).dist_eq ha] at small
    simpa only [r.move_join, hx] using small
  have u := bound _ small
  have v := bound _ small'
  obtain ⟨B, g⟩ := approx_descent d d' hy (A := (s.op b).arr.im) (by exact le_trans (Arr.im_le_full (s.op b).arr) (Eq.mpr (congrArg (fun x_1 => x_1.full ≤ (X * V.w.obj (z.set \ x.set)).full) (Hom.tgt_arr (s.op b))) (le_refl (X * V.w.obj (z.set \ x.set)).full)))
  rw [Slot.cut_im, Slot.cut_im] at g
  refine ⟨_, ⟨B, rfl⟩, ?_⟩
  rw [dist_comm] at v
  have g' := g.trans (dist_triangle _ a.arr.im _)
  have t := dist_triangle a.arr.im (((Venue.Patch.join (x) (y) (by exact d))).incl.op (s.op b)).arr.im (x.incl.cut B)
  rw [dist_comm a.arr.im (((Venue.Patch.join (x) (y) (by exact d))).incl.op (s.op b)).arr.im] at t
  linarith only [t, g', u, v]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
open Sheet
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
  {ι : Type} {V : Venue C ι} {X : C.Ob}
  {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
namespace Shift

def RelLab (r : V.Shift) (L M : Label V.obj.End G) : Prop :=
  ∀ s, r.Rel (L.event s) (M.event s)
variable {r : V.Shift} {L M : Label V.obj.End G}

theorem RelLab.map (h : r.RelLab L M) {g : G → H} (hg : Measurable g) :
    r.RelLab (L.map g) (M.map g) := by
  intro s
  by_cases hs : MeasurableSet s
  · rw [L.event_map hg hs, M.event_map hg hs]; exact h _
  · rw [Conjectures.Bsd.RadcomMegaC07C08.Label.event_nonmeas _ hs, Conjectures.Bsd.RadcomMegaC07C08.Label.event_nonmeas _ hs]; exact r.zero

theorem RelLab.pi {ι' : Type*} {J K : Label V.obj.End (ι' → G)}
    (h : ∀ i, r.RelLab (J.coord i) (K.coord i)) : r.RelLab J K :=
  J.event_induction_pi₂ K r.Rel r.closed r.zero
    (fun _ _ => r.one.sub) (fun _ _ _ _ => Rel.mul) h
variable [C.ProductLength]

theorem relLab_cylinder (r : V.Shift) (x : V.Patch X) (N : Label X.End G) :
    r.RelLab (x.incl.lab N) ((r.move x).incl.lab N) := by
  intro s
  rw [Slot.event_lab, Slot.event_lab]
  exact r.cylinder _ _

theorem RelLab.prob (h : r.RelLab L M) : L.prob = M.prob := by
  have : L.law = M.law := Label.law_eq_of_rr (fun s => (h s).rr_eq)
  rw [Label.prob, Label.prob, this]

theorem RelLab.uniq {J : Label V.obj.End G}
    (h : r.RelLab L M) (k : r.RelLab L J) : M = J :=
  Label.ext (fun s _ => (h s).uniq (k s))
end Shift
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
open Sheet

theorem fixed_lab {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Complete] [Splitting C] {ι : Type} {V : Venue C ι} {X : C.Ob}
    {G : Type*} [MeasurableSpace G]
    (x : V.Patch X) (L : Label V.obj.End G)
    (mobile : ∀ s : Finset ι, Disjoint x.set s →
      ∃ r : V.Shift, r.move x = x ∧ Disjoint s (s.map r.f) ∧ r.RelLab L L) :
    ∃ N : Label X.End G, x.incl.lab N = L := by
  apply x.incl.exists_lab V.pos
  intro t _
  apply fixed_im
  intro s hs
  obtain ⟨r, e, d, g⟩ := mobile s hs
  exact ⟨r, e, d, g t⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
end
end
end

-- C08.Split.Arena.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Venue Exchange Filter
open scoped Classical

inductive Cell
  | row (i : ℕ)
  | col (k : ℕ)
  | aux (i k : ℕ)

instance : Countable Cell := by
  let f : Cell → ℕ ⊕ ℕ ⊕ ℕ × ℕ
    | .row i => .inl i
    | .col k => .inr (.inl k)
    | .aux i k => .inr (.inr (i, k))
  have h : Function.Injective f := by
    rintro (_|_|_) (_|_|_) h <;> simp_all [f]
  exact h.countable
namespace Cell

def index : Cell → ℕ
  | .row i => i
  | .col k | .aux _ k => k

def place (p q : Equiv.Perm ℕ) : Cell ↪ Cell where
  toFun
    | .row i => .row (p i)
    | .col k => .col (q k)
    | .aux i k => .aux (p i) (q k)
  inj' := by rintro (_|_|_) (_|_|_) <;> simp

private theorem interval (m n : ℕ) :
    ∃ p : Equiv.Perm ℕ, FinPerm p ∧ (∀ i, i < m → p i = i) ∧
      (∀ i, m ≤ i → i < n → n ≤ p i) := by
  let f (i : ℕ) :=
    if i < m then i
    else if i < m + n then i + n
    else if i < m + n + n then i - n
    else i
  have h : Function.Involutive f := by intro i; dsimp [f]; split_ifs <;> omega
  refine ⟨h.toPerm, ?_, ?_, ?_⟩
  · change f =ᶠ[atTop] id
    filter_upwards [eventually_ge_atTop (m + n + n)] with i hi
    dsimp [f]; split_ifs <;> omega
  · intro i hi; exact ite_eq_left hi
  · intro i hi hn; change n ≤ f i; dsimp [f]; split_ifs <;> omega

theorem away (m : ℕ) (s : Finset Cell) (h : ∀ i, i < m → row i ∉ s) :
    ∃ p q : Equiv.Perm ℕ, FinPerm p ∧ FinPerm q ∧ (∀ i, i < m → p i = i) ∧
      Disjoint s (s.map (place p q)) := by
  let n := s.sup index + 1
  have b {i} (hi : i ∈ s) : i.index < n := Nat.lt_succ_of_le (Finset.le_sup hi)
  obtain ⟨p, hp, fp, gp⟩ := interval m n
  obtain ⟨q, hq, -, gq⟩ := interval 0 n
  refine ⟨p, q, hp, hq, fp, Finset.disjoint_left.mpr ?_⟩
  intro i hi hmap
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hmap
  apply (b hi).not_ge
  cases j with
  | row j => exact gp j (not_lt.mp (fun e => h j e hj)) (b hj)
  | col k => exact gq k k.zero_le (b hj)
  | aux j k => exact gq k k.zero_le (b hj)

theorem point (i : ℕ) : ∃ p : Equiv.Perm ℕ, FinPerm p ∧ p 0 = i := by
  refine ⟨Equiv.swap 0 i, ?_, Equiv.swap_apply_left ..⟩
  unfold FinPerm
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop 0] with j hj hk
  exact Equiv.swap_apply_of_ne_of_ne hk.ne' hj.ne'

theorem pair {i j : ℕ} (e : i ≠ j) :
    ∃ p : Equiv.Perm ℕ, FinPerm p ∧ p 0 = i ∧ p 1 = j := by
  obtain ⟨p, hp, hi⟩ := point i
  refine ⟨p.trans (Equiv.swap (p 1) j), ?_, ?_, Equiv.swap_apply_left ..⟩
  · unfold FinPerm at *
    filter_upwards [hp, eventually_gt_atTop (p 1), eventually_gt_atTop j] with k hk h₁ h₂
    rw [Equiv.trans_apply, hk]
    exact Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne'
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
      (p.injective.ne (by decide)) (by rwa [hi]), hi]
end Cell
variable {C : Sheet}

def Cell.color (B H : C.Ob) : Cell → C.Ob
  | .row _ | .col _ => B
  | .aux .. => H
variable [C.Tensor] [C.Rectangle] [C.Length]

structure Arena (B H : C.Ob) where
  V : Venue C Cell
  eqn (i) : Cell.color B H i = V.w.obj {i}
namespace Arena
variable {B H : C.Ob}

theorem nonempty [VenueTask] [C.ProductLength] (tail : Tail C)
    (hb : 0 < B.rk) (hh : 0 < H.rk) : Nonempty (Arena B H) := by
  obtain ⟨V, e⟩ := VenueTask.countable (Cell.color B H)
    (by rintro (_|_|_); exact hb; exact hb; exact hh) tail
  exact ⟨⟨V, e⟩⟩
variable (A : Arena B H)

def r (i : ℕ) : A.V.Patch B := A.V.atOne (.row i) (A.eqn (.row i))

def c (k : ℕ) : A.V.Patch B := A.V.atOne (.col k) (A.eqn (.col k))

def h (i k : ℕ) : A.V.Patch H := A.V.atOne (.aux i k) (A.eqn (.aux i k))

theorem rr {i j} (e : i ≠ j) : (Venue.Patch.Apart (A.r i) (A.r j)) :=
  apart_atOne (by simpa)

theorem cc {k l} (e : k ≠ l) : (Venue.Patch.Apart (A.c k) (A.c l)) :=
  apart_atOne (by simpa)

theorem rc (i k) : (Venue.Patch.Apart (A.r i) (A.c k)) :=
  apart_atOne (by simp)

theorem rh (i j k) : (Venue.Patch.Apart (A.r i) (A.h j k)) :=
  apart_atOne (by simp)

theorem ch (l i k) : (Venue.Patch.Apart (A.c l) (A.h i k)) :=
  apart_atOne (by simp)

theorem hh₁ {i j k l} (e : i ≠ j) : (Venue.Patch.Apart (A.h i k) (A.h j l)) :=
  apart_atOne (by simp [e])

theorem hh₂ {i j k l} (e : k ≠ l) : (Venue.Patch.Apart (A.h i k) (A.h j l)) :=
  apart_atOne (by simp [e])
section
variable (p q : Equiv.Perm ℕ)

def motion : A.V.Shift where
  f := Cell.place p q
  keep i := by rw [← A.eqn, ← A.eqn]; cases i <;> rfl

theorem move_r (i) : (A.motion p q).move (A.r i) = A.r (p i) :=
  Shift.move_atOne ..

theorem move_c (k) : (A.motion p q).move (A.c k) = A.c (q k) :=
  Shift.move_atOne ..

theorem move_h (i k) : (A.motion p q).move (A.h i k) = A.h (p i) (q k) :=
  Shift.move_atOne ..
end
variable [C.ProductLength] [C.Complete] [Splitting C]
  {G : Type*} [MeasurableSpace G]

theorem point (L : ℕ → Label A.V.obj.End G)
    (eqv : ∀ p q, FinPerm p → FinPerm q → ∀ i,
      (A.motion p q).RelLab (L i) (L (p i))) :
    ∃ M : Label B.End G, ∀ i, (A.r i).incl.lab M = L i := by
  obtain ⟨M, e⟩ := fixed_lab (A.r 0) (L 0) (by
    intro s hs
    obtain ⟨p, q, hp, hq, fp, d⟩ := Cell.away 1 s (by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact Finset.disjoint_singleton_left.mp hs)
    have f := fp 0 (by decide)
    exact ⟨A.motion p q, by rw [move_r, f], d, by simpa only [f] using eqv p q hp hq 0⟩)
  refine ⟨M, fun i => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Cell.point i
  rw [← A.move_r p 1]
  apply ((A.motion p 1).relLab_cylinder _ _).uniq
  rw [e]
  exact eqv _ 1 hp EventuallyEq.rfl _

theorem pair (L : ℕ → ℕ → Label A.V.obj.End G)
    (eqv : ∀ p q, FinPerm p → FinPerm q → ∀ i j,
      (A.motion p q).RelLab (L i j) (L (p i) (p j))) :
    ∃ M : Label (B * B).End G, ∀ i j (_ : i ≠ j),
      ((Venue.Patch.join (A.r i) (A.r j) (by (expose_names; exact rr A h)))).incl.lab M = L i j := by
  have : (0 : ℕ) ≠ 1 := by decide
  obtain ⟨M, e⟩ := fixed_lab ((Venue.Patch.join (A.r 0) (A.r 1) (by exact rr A this))) (L 0 1) (by
    intro s hs
    obtain ⟨p, q, hp, hq, fp, d⟩ := Cell.away 2 s (by
      intro i hi
      apply Finset.disjoint_left.mp hs
      change Cell.row i ∈ ({Cell.row 0} : Finset Cell) ∪ {Cell.row 1}
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp)
    have f := fp 0 (by decide)
    have g := fp 1 (by decide)
    exact ⟨A.motion p q, by simp only [Shift.move_join, move_r, f, g],
      d, by simpa only [f, g] using eqv p q hp hq 0 1⟩)
  refine ⟨M, fun i j hij => ?_⟩
  obtain ⟨p, hp, rfl, rfl⟩ := Cell.pair hij
  have g := (A.motion p 1).relLab_cylinder ((Venue.Patch.join (A.r 0) (A.r 1) (by exact rr A this))) M
  simp only [e, Shift.move_join, move_r] at g
  exact g.uniq (eqv p 1 hp EventuallyEq.rfl 0 1)
end Arena
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Good.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Arr Venue Label MeasureTheory
local instance {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ranked] : C.FlatRects := ProductLength.flatRects
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
  {K : Type*} [MeasurableSpace K] [Group K] [MeasurableMul₂ K] [StandardBorelSpace K]
  {Ω : Type*} [MeasurableSpace Ω]

theorem good_prod {D B U : C.Ob} {f : C.Arr} (m : f.Mono)
    {L M N : Label D.End K} {L' M' N' : Label B.End K}
    (hL : L.Intertwines L' f) (hM : M.Intertwines M' f) (hN : N.Intertwines N' f)
    (s : Slot B U) (pos : 0 < U.rk)
    (J : Label U.End Ω) {P : Set Ω} (hp : MeasurableSet P) (hi : s.cut f.im = J.cut P)
    {a b c : Ω → K} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (ea : s.lab L' = J.map a) (eb : s.lab M' = J.map b) (ec : s.lab N' = J.map c)
    (eqn : ∀ᵐ x ∂J.law, x ∈ P → a x * b x = c x) :
    L.IsProd M N := by
  have h' : L'.Commutes M' := by
    rw [← s.lab_commutes_iff pos, ea, eb]
    exact J.commutes_map _ _
  have h := commutes_of_mono hL hM m h'
  have g : (L.pair M).Intertwines (L'.pair M') f := by
    apply intertwines_prod
    · rw [fst_pair h, fst_pair h']; exact hL
    · rw [snd_pair h, snd_pair h']; exact hM
  have k := g.map measurable_mul
  have e : s.lab ((L'.pair M').map (fun x => x.1 * x.2)) =
      J.map (a * b) := by
    rw [s.lab_map _ measurable_mul, s.lab_pair h', ea, eb, J.pair_map_map ha hb]
    exact J.map_map measurable_mul (ha.prodMk hb)
  refine ⟨_, fst_pair h, snd_pair h, ext_cut fun t ht => ?_⟩
  have := hL.on
  apply (m.map_inj (by exact le_trans (cut_le_full ((L.pair M).map fun x => x.1 * x.2) t) (Eq.mpr (congrArg (fun x => D.full ≤ x.full) (on_iff.mp this).left) (le_refl D.full))) (by exact le_trans (cut_le_full N t) (Eq.mpr (congrArg (fun x => D.full ≤ x.full) (on_iff.mp this).left) (le_refl D.full)))).mp
  apply (s.cut_inj pos (by exact le_trans (map_le_full f (((L.pair M).map fun x => x.1 * x.2).cut t)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp this).right) (le_refl B.full))) (by exact le_trans (map_le_full f (N.cut t)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp this).right) (le_refl B.full)))).mp
  rw [k.map_cut, hN.map_cut, s.cut_inf, s.cut_inf, hi, ← Slot.cut_lab, ← Slot.cut_lab,
    e, ec, J.cut_map (ha.mul hb) ht, J.cut_map hc ht, ← J.cut_inter hp (ht.preimage (ha.mul hb)),
    ← J.cut_inter hp (ht.preimage hc)]
  rw [J.cut_eq_iff (hp.inter (ht.preimage (ha.mul hb))) (hp.inter (ht.preimage hc))]
  filter_upwards [eqn] with x h
  change (x ∈ P ∧ a x * b x ∈ t) ↔ (x ∈ P ∧ c x ∈ t)
  by_cases hx : x ∈ P
  · rw [h hx]
  · simp [hx]
variable {ι : Type} {V : Venue C ι} {B X Y : C.Ob}

omit [C.Length] [C.ProductLength] [C.Complete] in
theorem cut_product [C.PureRects] {U W : C.Cut} (hu : U ≤ X.full) (hw : W ≤ Y.full) :
    U * W = (Slot.right X Y).cut U ⊓ (Slot.left X Y).cut W := by
  rw [Slot.right_cut _ hu, Slot.left_cut _ hw, Cut.exchange hu hw]

theorem Venue.Patch.cut_product [C.PureRects] {x : V.Patch X} {y : V.Patch Y} (d : (Venue.Patch.Apart (x) (y)))
    {U W : C.Cut} (hu : U ≤ X.full) (hw : W ≤ Y.full) :
    ((Venue.Patch.join (x) (y) (by exact d))).incl.cut (U * W) = x.incl.cut U ⊓ y.incl.cut W := by
  rw [Split.cut_product hu hw, Slot.cut_inf, ← Slot.comp_cut, ← Slot.comp_cut,
    Patch.right, Patch.left]

theorem good_cocycle [C.Ab] (r : ℕ → V.Patch B) (d : ∀ i j, i ≠ j → (Venue.Patch.Apart (r i) (r j)))
    (Z : Label (B * B).End K) (G : Label B.End Bool)
    (J : Label V.obj.End Ω) (z : ℕ → ℕ → Ω → K) (g : ℕ → Ω → Bool)
    (hz : ∀ i j, Measurable (z i j)) (hg : ∀ i, Measurable (g i))
    (ez : ∀ i j (_ : i ≠ j), ((Venue.Patch.join (r i) (r j) (by (expose_names; exact d i j h)))).incl.lab Z = J.map (z i j))
    (eg : ∀ i, (r i).incl.lab G = J.map (g i))
    (eqn : ∀ᵐ x ∂J.prob, g 0 x → g 1 x → g 2 x → z 0 1 x * z 1 2 x = z 0 2 x) :
    ∃ (D : C.Ob) (f : C.Arr) (Y : Label (D * D).End K),
      ((Sheet.Arr.On f D B)) ∧ f.Mono ∧ D.rk = J.prob.real {x | g 0 x} * B.rk ∧
      Y.Intertwines Z (f * f) ∧ Y.IsCocycle := by
  have := ProductLength.biexact (C := C)
  let u := G.cut {true}
  have hu : u ≤ B.full := G.cut_le_full _
  let D := B.sub u
  let f := B.incl u
  have hf : (Sheet.Arr.On f D B) := by unfold f D; exact on_iff.mpr ⟨src_incl B u, tgt_incl B u⟩
  have mf : f.Mono := B.mono_incl u
  have im : f.im = u := Ob.im_incl hu
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have c₁ : Z.Commutes ((Slot.right B B).lab G) := by
    rw [← ((Venue.Patch.join (r 0) (r 1) (by exact d 0 1 h01))).incl.lab_commutes_iff V.pos, ez _ _ h01,
      ← Slot.comp_lab, Patch.right, eg]
    exact J.commutes_map _ _
  have c₂ : Z.Commutes ((Slot.left B B).lab G) := by
    rw [← ((Venue.Patch.join (r 0) (r 1) (by exact d 0 1 h01))).incl.lab_commutes_iff V.pos, ez _ _ h01,
      ← Slot.comp_lab, Patch.left, eg]
    exact J.commutes_map _ _
  obtain ⟨Y, hY⟩ := Z.exists_pull (hf.mul hf) (by exact Mono.mul mf mf) (by
    rw [im_mul, im, cut_product hu hu]
    unfold u
    rw [← Slot.cut_lab, ← Slot.cut_lab]
    exact (c₁.stable_cut _).inf (c₂.stable_cut _))
  have ht := measurableSet_singleton true
  refine ⟨D, f, Y, hf, mf, ?_, hY, ?_⟩
  · change _ = J.prob.real ((g 0) ⁻¹' {true}) * B.rk
    rw [Measure.real, ← Measure.map_apply (hg 0) ht, ← Measure.real, ← J.prob_map (hg 0), ← eg, Slot.prob_lab _ _ V.pos,
      G.prob_real, Hom.rr_one, div_mul_cancel₀ _ ((r 0).incl.pos V.pos).ne']
    exact (Ob.rk_sub _ _ hu).trans (G.len_proj ht)
  have h12' : ((Slot.right (D * D) D).lab Y).Intertwines
      ((Slot.right (B * B) B).lab Z) (f * f * f) := by
    rw [Slot.right_lab, Slot.right_lab]
    exact hY.tensorRight hf
  have h23' : ((Slot.last D D D).lab Y).Intertwines
      ((Slot.last B B B).lab Z) (f * f * f) := by
    rw [Slot.last_lab, Slot.last_lab, mul_assoc f]
    exact (hY.tensorLeft hf).of_same (rehost_same _ (mul_assoc ..).symm)
      (rehost_same _ (mul_assoc ..).symm)
  have h13' : ((Slot.mid D D D).lab Y).Intertwines
      ((Slot.mid B B B).lab Z) (f * f * f) := by
    rw [Slot.mid_lab, Slot.mid_lab]
    exact hY.insertFactor hf hf hf
  rw [IsCocycle, Slot.triangle]
  have hp := ((ht.preimage (hg 0)).inter (ht.preimage (hg 1))).inter (ht.preimage (hg 2))
  apply good_prod (by exact Mono.mul (Mono.mul mf mf) mf) h12' h23' h13' ((Venue.Patch.join ((Venue.Patch.join (r 0) (r 1) (by exact d 0 1 h01))) (r 2) (by exact (Patch.apart_join_left (d 0 1 h01)).mpr ⟨d 0 2 h02, d 1 2 h12⟩))).incl V.pos J hp _
    (hz 0 1) (hz 1 2) (hz 0 2)
  · (focus (rewrite [← Slot.comp_lab, Patch.right, ez]; rotate_left; exact h01; try with_reducible rfl))
  · (focus (rewrite [← Slot.comp_lab, Patch.last, ez]; rotate_left; exact h12; exact d 0 2 h02; exact d 1 2 h12; try with_reducible rfl))
  · (focus (rewrite [← Slot.comp_lab, Patch.mid, ez]; rotate_left; exact h02; exact d 0 2 h02; exact d 1 2 h12; try with_reducible rfl))
  · rw [J.ae_prob] at eqn
    exact eqn.mono (fun x e hx => e hx.1.1 hx.1.2 hx.2)
  · have e (i) : (r i).incl.cut u = J.cut (g i ⁻¹' {true}) := by
      rw [← J.cut_map (hg i) ht, ← eg, Slot.cut_lab]
    (focus (rewrite [im_mul, im_mul, im, Patch.cut_product, Patch.cut_product, e, e, e, ← J.cut_inter (ht.preimage (hg 0)) (ht.preimage (hg 1)), ← J.cut_inter ((ht.preimage (hg 0)).inter (ht.preimage (hg 1))) (ht.preimage (hg 2))]; rotate_left; exact hu; exact hu; exact Cut.mul_le_full hu hu; exact hu; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.CorrectBuild.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Venue Exchange Label MeasureTheory
section
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
  {B H : C.Ob} {K : Type} [MeasurableSpace K]

private theorem via_col {ι : Type} {V : Venue C ι}
    (x y z : V.Patch B) (u v : V.Patch H)
    (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (u) (v))) (f : (Venue.Patch.Apart (z) ((Venue.Patch.join (u) (v) (by exact e))))) (g : (Venue.Patch.Apart ((Venue.Patch.join (x) (y) (by exact d))) ((Venue.Patch.join (z) (((Venue.Patch.join (u) (v) (by exact e)))) (by exact (Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)))))
    {T : Label (B * B * H).End K} (ht : TestCol T) :
    (((Venue.Patch.join ((Venue.Patch.join (x) (z) (by exact ((Patch.apart_join_left d).mp ((Patch.apart_join_right ((Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)).mp g).left).left))) (u) (by exact (Patch.apart_join_left ((Patch.apart_join_left d).mp ((Patch.apart_join_right ((Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)).mp g).left).left).mpr ⟨((Patch.apart_join_left d).mp ((Patch.apart_join_right e).mp ((Patch.apart_join_right ((Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((Patch.apart_join_right e).mp f).left⟩))).incl.lab T).Commutes (((Venue.Patch.join ((Venue.Patch.join (y) (z) (by exact ((Patch.apart_join_left d).mp ((Patch.apart_join_right ((Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)).mp g).left).right))) (v) (by exact (Patch.apart_join_left ((Patch.apart_join_left d).mp ((Patch.apart_join_right ((Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)).mp g).left).right).mpr ⟨((Patch.apart_join_left d).mp ((Patch.apart_join_right e).mp ((Patch.apart_join_right ((Patch.apart_join_right e).mpr ⟨((Patch.apart_join_right e).mp f).left, ((Patch.apart_join_right e).mp f).right⟩)).mp g).right).right).right, ((Patch.apart_join_right e).mp f).right⟩))).incl.lab T) := by
  rw [← Patch.test₁ d e f g, ← Patch.test₂ d e f g, Slot.comp_lab, Slot.comp_lab]
  exact Slot.lab_commutes _ ht
namespace Arena
variable (A : Arena B H) {T : Label (B * B * H).End K}

private def entry (T : Label (B * B * H).End K) (i k : ℕ) : Label A.V.obj.End K :=
  ((Venue.Patch.join ((Venue.Patch.join (A.r i) (A.c k) (by exact rc A i k))) (A.h i k) (by exact (Patch.apart_join_left (rc A i k)).mpr ⟨rh A i i k, ch A k i k⟩))).incl.lab T

private theorem commute (ht : Test T) :
    Pairwise fun i j : ℕ × ℕ => (A.entry T i.1 i.2).Commutes (A.entry T j.1 j.2) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ e
  change (A.entry T i k).Commutes (A.entry T j l)
  by_cases p : i = j
  · subst j
    have : k ≠ l := by simpa using e
    have h := via_col (A.c k) (A.c l) (A.r i) (A.h i k) (A.h i l)
      (by exact cc A this) (by exact hh₂ A this) (by exact (Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩) (by exact (Patch.apart_join_right ((Patch.apart_join_right (hh₂ A this)).mpr ⟨((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).left, ((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).right⟩)).mpr ⟨(Patch.apart_join_left (cc A this)).mpr ⟨Patch.Apart.symm (rc A i k), Patch.Apart.symm (rc A i l)⟩, (Patch.apart_join_right (hh₂ A this)).mpr ⟨(Patch.apart_join_left (cc A this)).mpr ⟨ch A k i k, ch A l i k⟩, (Patch.apart_join_left (cc A this)).mpr ⟨ch A k i l, ch A l i l⟩⟩⟩) ht.row
    (focus (rewrite [← Slot.comp_lab, Patch.revTest, ← Slot.comp_lab, Patch.revTest] at h; rotate_left; exact (Patch.apart_join_left ((Patch.apart_join_left (cc A this)).mp ((Patch.apart_join_right ((Patch.apart_join_right (hh₂ A this)).mpr ⟨((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).left, ((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).right⟩)).mp ((Patch.apart_join_right ((Patch.apart_join_right (hh₂ A this)).mpr ⟨((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).left, ((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).right⟩)).mpr ⟨(Patch.apart_join_left (cc A this)).mpr ⟨Patch.Apart.symm (rc A i k), Patch.Apart.symm (rc A i l)⟩, (Patch.apart_join_right (hh₂ A this)).mpr ⟨(Patch.apart_join_left (cc A this)).mpr ⟨ch A k i k, ch A l i k⟩, (Patch.apart_join_left (cc A this)).mpr ⟨ch A k i l, ch A l i l⟩⟩⟩)).left).right).mpr ⟨ch A l i l, rh A i i l⟩; exact (Patch.apart_join_left ((Patch.apart_join_left (cc A this)).mp ((Patch.apart_join_right ((Patch.apart_join_right (hh₂ A this)).mpr ⟨((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).left, ((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).right⟩)).mp ((Patch.apart_join_right ((Patch.apart_join_right (hh₂ A this)).mpr ⟨((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).left, ((Patch.apart_join_right (hh₂ A this)).mp ((Patch.apart_join_right (hh₂ A this)).mpr ⟨rh A i i k, rh A i i l⟩)).right⟩)).mpr ⟨(Patch.apart_join_left (cc A this)).mpr ⟨Patch.Apart.symm (rc A i k), Patch.Apart.symm (rc A i l)⟩, (Patch.apart_join_right (hh₂ A this)).mpr ⟨(Patch.apart_join_left (cc A this)).mpr ⟨ch A k i k, ch A l i k⟩, (Patch.apart_join_left (cc A this)).mpr ⟨ch A k i l, ch A l i l⟩⟩⟩)).left).left).mpr ⟨ch A k i k, rh A i i k⟩; try with_reducible rfl))
    exact h
  by_cases q : k = l
  · subst l
    exact via_col (A.r i) (A.r j) (A.c k) (A.h i k) (A.h j k)
      (by exact rr A p) (by exact hh₁ A p) (by exact (Patch.apart_join_right (hh₁ A p)).mpr ⟨ch A k i k, ch A k j k⟩) (by exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A p)).mpr ⟨((Patch.apart_join_right (hh₁ A p)).mp ((Patch.apart_join_right (hh₁ A p)).mpr ⟨ch A k i k, ch A k j k⟩)).left, ((Patch.apart_join_right (hh₁ A p)).mp ((Patch.apart_join_right (hh₁ A p)).mpr ⟨ch A k i k, ch A k j k⟩)).right⟩)).mpr ⟨(Patch.apart_join_left (rr A p)).mpr ⟨rc A i k, rc A j k⟩, (Patch.apart_join_right (hh₁ A p)).mpr ⟨(Patch.apart_join_left (rr A p)).mpr ⟨rh A i i k, rh A j i k⟩, (Patch.apart_join_left (rr A p)).mpr ⟨rh A i j k, rh A j j k⟩⟩⟩) ht.col
  exact Patch.commutes (by exact (Patch.apart_join_right (entry._proof_1 A j l)).mpr ⟨(Patch.apart_join_right (rc A j l)).mpr ⟨(Patch.apart_join_left (entry._proof_1 A i k)).mpr ⟨(Patch.apart_join_left (rc A i k)).mpr ⟨rr A p, Patch.Apart.symm (rc A j k)⟩, Patch.Apart.symm (rh A j i k)⟩, (Patch.apart_join_left (entry._proof_1 A i k)).mpr ⟨(Patch.apart_join_left (rc A i k)).mpr ⟨rc A i l, cc A q⟩, Patch.Apart.symm (ch A l i k)⟩⟩, (Patch.apart_join_left (entry._proof_1 A i k)).mpr ⟨(Patch.apart_join_left (rc A i k)).mpr ⟨rh A i j l, ch A k j l⟩, hh₁ A p⟩⟩) T T
variable [MetricSpace K] [CompactSpace K] [BorelSpace K]

private def joint (T : Label (B * B * H).End K) : Label A.V.obj.End (Grid K) :=
  Label.pi fun i => A.entry T i.1 i.2

private theorem coord_joint (ht : Test T) (i : ℕ × ℕ) :
    (A.joint T).coord i = A.entry T i.1 i.2 :=
  coord_pi (A.commute ht) i

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
private theorem meas_shift (p q) : Measurable (shift (K := K) p q) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem equiv (ht : Test T) (p q : Equiv.Perm ℕ) :
    (A.motion p q).RelLab (A.joint T) ((A.joint T).map (shift p q)) := by
  apply Shift.RelLab.pi
  intro i
  have e : ((A.joint T).map (shift p q)).coord i =
      (A.joint T).coord (p i.1, q i.2) :=
    (A.joint T).map_map (measurable_pi_apply i) (meas_shift p q)
  rw [e, A.coord_joint ht, A.coord_joint ht]
  have h := (A.motion p q).relLab_cylinder ((Venue.Patch.join ((Venue.Patch.join (A.r i.1) (A.c i.2) (by exact rc A i.1 i.2))) (A.h i.1 i.2) (by exact (Patch.apart_join_left (rc A i.1 i.2)).mpr ⟨rh A i.1 i.1 i.2, ch A i.2 i.1 i.2⟩))) T
  simp only [Shift.move_join, move_r, move_c, move_h] at h
  exact h

private theorem symm (ht : Test T) : SymGrid (A.joint T).prob :=
  fun p q _ _ => ⟨meas_shift p q, by
    rw [← Label.prob_map _ (meas_shift p q), ← (A.equiv ht p q).prob]⟩

private theorem equiv_map (ht : Test T) (p q : Equiv.Perm ℕ)
    {G : Type} [MeasurableSpace G] {u v : Grid K → G}
    (hu : Measurable u) (hv : Measurable v)
    (eqn : ∀ᵐ x ∂(A.joint T).prob, u (shift p q x) = v x) :
    (A.motion p q).RelLab ((A.joint T).map u) ((A.joint T).map v) := by
  rw [Label.ae_prob] at eqn
  rw [← (A.joint T).map_congr (hu.comp (meas_shift p q)) hv eqn,
    ← Label.map_map _ hu (meas_shift p q)]
  exact (A.equiv ht p q).map hu

private theorem compare {X : C.Ob} (x : A.V.Patch X) (L M : Label X.End K)
    {u v : Grid K → K} (hu : Measurable u) (hv : Measurable v)
    (hl : x.incl.lab L = (A.joint T).map u) (hm : x.incl.lab M = (A.joint T).map v) :
    L.Commutes M ∧ meanDist L M = ∫ t, dist (u t) (v t) ∂(A.joint T).prob := by
  have h : L.Commutes M := by
    rw [← x.incl.lab_commutes_iff A.V.pos, hl, hm]
    exact (A.joint T).commutes_map _ _
  refine ⟨h, ?_⟩
  rw [meanDist, ← x.incl.prob_lab _ A.V.pos, x.incl.lab_pair h, hl, hm,
    Label.pair_map_map _ hu hv, Label.prob_map _ (hu.prodMk hv),
    integral_map (hu.prodMk hv).aemeasurable continuous_dist.aestronglyMeasurable]
variable [Group K] [IsTopologicalGroup K]

private theorem meas_link (i j k) : Measurable (Exchange.link (K := K) i j k) :=
  (measurable_pi_apply _).mul (measurable_pi_apply _).inv

private theorem link_eq (ht : Test T) {i j : ℕ} (_ : i ≠ j) (k : ℕ) :
    ((Venue.Patch.join ((Venue.Patch.join (A.r i) (A.r j) (by (expose_names; exact rr A h)))) (((Venue.Patch.join (A.c k) (((Venue.Patch.join (A.h i k) (A.h j k) (by (expose_names; exact hh₁ A h))))) (by (expose_names; exact (Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩))))) (by (expose_names; exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩)).mpr ⟨(Patch.apart_join_left (rr A h)).mpr ⟨rc A i k, rc A j k⟩, (Patch.apart_join_right (hh₁ A h)).mpr ⟨(Patch.apart_join_left (rr A h)).mpr ⟨rh A i i k, rh A j i k⟩, (Patch.apart_join_left (rr A h)).mpr ⟨rh A i j k, rh A j j k⟩⟩⟩)))).incl.lab (Split.link T) =
      (A.joint T).map (Exchange.link i j k) := by
  have m : Measurable (fun x : K × K => x.1 * x.2⁻¹) := measurable_fst.mul measurable_snd.inv
  (focus (rewrite [Split.link, Slot.lab_map _ _ m, Slot.lab_pair _ ht.col, ← Slot.comp_lab, ← Slot.comp_lab, Patch.test₁, Patch.test₂]; rotate_left; (expose_names; exact (Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩); (expose_names; exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A h)).mpr ⟨((Patch.apart_join_right (hh₁ A h)).mp ((Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩)).left, ((Patch.apart_join_right (hh₁ A h)).mp ((Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩)).right⟩)).mpr ⟨(Patch.apart_join_left (rr A h)).mpr ⟨rc A i k, rc A j k⟩, (Patch.apart_join_right (hh₁ A h)).mpr ⟨(Patch.apart_join_left (rr A h)).mpr ⟨rh A i i k, rh A j i k⟩, (Patch.apart_join_left (rr A h)).mpr ⟨rh A i j k, rh A j j k⟩⟩⟩); (expose_names; exact (Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩); (expose_names; exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A h)).mpr ⟨((Patch.apart_join_right (hh₁ A h)).mp ((Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩)).left, ((Patch.apart_join_right (hh₁ A h)).mp ((Patch.apart_join_right (hh₁ A h)).mpr ⟨ch A k i k, ch A k j k⟩)).right⟩)).mpr ⟨(Patch.apart_join_left (rr A h)).mpr ⟨rc A i k, rc A j k⟩, (Patch.apart_join_right (hh₁ A h)).mpr ⟨(Patch.apart_join_left (rr A h)).mpr ⟨rh A i i k, rh A j i k⟩, (Patch.apart_join_left (rr A h)).mpr ⟨rh A i j k, rh A j j k⟩⟩⟩); try with_reducible rfl))
  change ((A.entry T i k).pair (A.entry T j k)).map _ = _
  have e (i) : (A.joint T).map (fun t => t (i, k)) = A.entry T i k :=
    A.coord_joint ht (i, k)
  rw [← e, ← e, Label.pair_map_map _ (measurable_pi_apply _) (measurable_pi_apply _)]
  exact Label.map_map _ m ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

private theorem rectangle (ht : Test T) :
    rectComm (Split.link T) ∧ Split.defect (Split.link T) = Exchange.defect (A.joint T).prob := by
  have d : (0 : ℕ) ≠ 1 := by decide
  apply A.compare
    ((Venue.Patch.join ((Venue.Patch.join ((Venue.Patch.join (A.r 0) (A.r 1) (by exact rr A d))) (((Venue.Patch.join (A.c 0) (((Venue.Patch.join (A.h 0 0) (A.h 1 0) (by exact hh₁ A d)))) (by exact (Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)))) (by exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 0, rc A 1 0⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 0, rh A 1 0 0⟩, (Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 0, rh A 1 1 0⟩⟩⟩))) (((Venue.Patch.join (A.c 1) (((Venue.Patch.join (A.h 0 1) (A.h 1 1) (by exact hh₁ A d)))) (by exact (Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 1 0 1, ch A 1 1 1⟩)))) (by exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 1 0 1, ch A 1 1 1⟩)).mpr ⟨(Patch.apart_join_left ((Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 0, rc A 1 0⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 0, rh A 1 0 0⟩, (Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 0, rh A 1 1 0⟩⟩⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 1, rc A 1 1⟩, (Patch.apart_join_left ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨cc A d, (Patch.apart_join_left (hh₁ A d)).mpr ⟨Patch.Apart.symm (ch A 1 0 0), Patch.Apart.symm (ch A 1 1 0)⟩⟩⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left ((Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 0, rc A 1 0⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 0, rh A 1 0 0⟩, (Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 0, rh A 1 1 0⟩⟩⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 1, rh A 1 0 1⟩, (Patch.apart_join_left ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨ch A 0 0 1, (Patch.apart_join_left (hh₁ A d)).mpr ⟨hh₂ A d, hh₂ A d⟩⟩⟩, (Patch.apart_join_left ((Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 0, rc A 1 0⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 0, rh A 1 0 0⟩, (Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 0, rh A 1 1 0⟩⟩⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 1, rh A 1 1 1⟩, (Patch.apart_join_left ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨ch A 0 1 1, (Patch.apart_join_left (hh₁ A d)).mpr ⟨hh₁ A d, hh₂ A d⟩⟩⟩⟩⟩)))
    _ _ (meas_link 0 1 0) (meas_link 0 1 1)
  · rw [← Slot.comp_lab, Patch.right, A.link_eq ht d]
  · (focus (rewrite [← Slot.comp_lab, Patch.mid, A.link_eq ht d]; rotate_left; exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 1 0 1, ch A 1 1 1⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 1, rc A 1 1⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 1, rh A 1 0 1⟩, (Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 1, rh A 1 1 1⟩⟩⟩; exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 1 0 1, ch A 1 1 1⟩)).mpr ⟨(Patch.apart_join_left ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨cc A d, (Patch.apart_join_left (hh₁ A d)).mpr ⟨Patch.Apart.symm (ch A 1 0 0), Patch.Apart.symm (ch A 1 1 0)⟩⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨ch A 0 0 1, (Patch.apart_join_left (hh₁ A d)).mpr ⟨hh₂ A d, hh₂ A d⟩⟩, (Patch.apart_join_left ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨ch A 0 1 1, (Patch.apart_join_left (hh₁ A d)).mpr ⟨hh₁ A d, hh₂ A d⟩⟩⟩⟩; try with_reducible rfl))

private theorem correct [C.Ab] [Splitting C] (ht : Test T) {ε : ℝ}
    [IsProbabilityMeasure (A.joint T).prob] (h : Alignment (A.joint T).prob ε) :
    Corrected ε (Split.link T) := by
  obtain ⟨G, g⟩ := A.point (fun i => (A.joint T).map (h.g i))
    (fun p q hp hq i => A.equiv_map ht p q (h.meas_g i) (h.meas_g _) (h.eq_g p q hp hq i))
  obtain ⟨Z, z⟩ := A.pair (fun i j => (A.joint T).map (h.z i j))
    (fun p q hp hq i j => A.equiv_map ht p q (h.meas_z i j) (h.meas_z _ _) (h.eq_z p q hp hq i j))
  have d : (0 : ℕ) ≠ 1 := by decide
  obtain ⟨comm, dist_eq⟩ := A.compare (T := T)
    ((Venue.Patch.join ((Venue.Patch.join (A.r 0) (A.r 1) (by exact rr A d))) (((Venue.Patch.join (A.c 0) (((Venue.Patch.join (A.h 0 0) (A.h 1 0) (by exact hh₁ A d)))) (by exact (Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)))) (by exact (Patch.apart_join_right ((Patch.apart_join_right (hh₁ A d)).mpr ⟨ch A 0 0 0, ch A 0 1 0⟩)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rc A 0 0, rc A 1 0⟩, (Patch.apart_join_right (hh₁ A d)).mpr ⟨(Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 0 0, rh A 1 0 0⟩, (Patch.apart_join_left (rr A d)).mpr ⟨rh A 0 1 0, rh A 1 1 0⟩⟩⟩)))
    ((Slot.right _ (colHost B H)).lab Z) _
    (h.meas_z 0 1) (meas_link 0 1 0) (by (focus (rewrite [← Slot.comp_lab, Patch.right, z]; rotate_left; exact d; try with_reducible rfl)))
    (A.link_eq ht d 0)
  obtain ⟨D, f, Y, hf, m, e, hw, hc⟩ := good_cocycle A.r (fun _ _ => A.rr)
    Z G (A.joint T) h.z h.g h.meas_z h.meas_g z g (h.cocycle 0 1 2)
  refine ⟨Z, comm, dist_eq.le.trans h.close, D, f, Y, hf, m, ?_, hw, hc⟩
  rw [e]
  apply mul_le_mul_of_nonneg_right _ B.rk_nonneg
  have hn : MeasurableSet {x | h.g 0 x = false} :=
    (measurableSet_singleton false).preimage (h.meas_g 0)
  rw [show {x | h.g 0 x = true} = {x | h.g 0 x = false}ᶜ by ext; simp, probReal_compl_eq_one_sub hn]
  exact sub_le_sub_left h.bad 1
end Arena
end

theorem correctTask [VenueTask] : CorrectTask where
  correct := by
    intro C _ _ _ _ _ _ _ tail K _ _ _ _ _ _ align ε he
    obtain ⟨δ, hd, fix⟩ := align ε he
    refine ⟨δ, hd, ?_⟩
    intro B H hb hh T ht
    obtain ⟨A⟩ := Arena.nonempty tail hb hh
    obtain ⟨comm, e⟩ := A.rectangle ht
    refine ⟨comm, fun h => ?_⟩
    have : Nontrivial A.V.obj.End := ⟨1, 0, fun h => A.V.pos.ne' (by
      rw [← Ob.Hom.rr_one, h]; simp)⟩
    obtain ⟨a⟩ := fix _ inferInstance (A.symm ht) (e.ge.trans h)
    exact A.correct ht a
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C08.Split.Execute.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

class ExecuteTask [UPTheory] : Prop where
  execute
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym]
    [Splitting C] (tail : Tail C)
    (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (align : Exchange.Alignable K)
    (B H : F.UPLink) (hB : 0 < B.tgt.rk) (hH : 0 < H.tgt.rk)
    (L : Label (B.tgt * B.tgt).End K) (hL : L.IsCocycle)
    (T : ∀ i, Label (B.src i * B.src i * H.src i).End K) (hT : ∀ i, Test (T i))
    (lim : (B * B * H).Lim T ((Slot.right _ H.tgt).lab L)) :
    ∃ M, L.Splits M
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.ExecuteBuild.lean
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Filter MeasureTheory Label
open scoped Topology
namespace Exec
variable {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
  {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {X Y : D.Ob}

theorem div_right {L M N : Label X.End K} (p : IsProd L M N) :
    (N.pair M).map (fun x => x.1 * x.2⁻¹) = L := by
  obtain ⟨J,rfl,rfl,rfl⟩ := p
  have h : (J.map (fun x => x.1 * x.2)).pair J.snd =
      J.map (fun x => (x.1 * x.2, x.2)) :=
    pair_eq (J.map_map measurable_fst (by fun_prop)) (J.map_map measurable_snd (by fun_prop))
  rw [h,map_map _ (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,Label.fst]
open Venue in
theorem link_right [VenueTask] (hx : 0 < X.rk) (hy : 0 < Y.rk)
    {L : Label (X*X).End K} (p : L.IsCocycle) :
    link ((Slot.right _ Y).lab L) = (Slot.right _ (colHost X Y)).lab L := by
  unfold link colHost
  apply div_right
  obtain ⟨V,x,y,d⟩ := twoColors (p := 3) (q := 3) hx hy
  have := fin3
  (focus (rewrite [← ((Venue.Patch.join ((Venue.Patch.join (x 0) (x 1) (by exact (fun i j a => d.right.left i j a) 0 1 this.left))) (((Venue.Patch.join (x 2) (((Venue.Patch.join (y 0) (y 1) (by exact (fun i j a => d.right.right i j a) 0 1 this.left)))) (by exact (Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩)))) (by exact (Patch.apart_join_right ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩)).mpr ⟨(Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, (fun i j a => d.right.left i j a) 1 2 this.right.right⟩, (Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 0 0, (fun i j => d.left i j) 1 0⟩, (Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j => d.left i j) 1 1⟩⟩⟩))).incl.lab_prod_iff V.pos, ← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.test₂, ← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.test₁, ← Slot.comp_lab, Patch.right, ← Patch.triangle]; rotate_left; exact (Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩; exact (Patch.apart_join_right ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mp ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩)).left, ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mp ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩)).right⟩)).mpr ⟨(Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, (fun i j a => d.right.left i j a) 1 2 this.right.right⟩, (Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 0 0, (fun i j => d.left i j) 1 0⟩, (Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j => d.left i j) 1 1⟩⟩⟩; exact (Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩; exact (Patch.apart_join_right ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mp ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩)).left, ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mp ((Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 2 0, (fun i j => d.left i j) 2 1⟩)).right⟩)).mpr ⟨(Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, (fun i j a => d.right.left i j a) 1 2 this.right.right⟩, (Patch.apart_join_right ((fun i j a => d.right.right i j a) 0 1 this.left)).mpr ⟨(Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 0 0, (fun i j => d.left i j) 1 0⟩, (Patch.apart_join_left ((fun i j a => d.right.left i j a) 0 1 this.left)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j => d.left i j) 1 1⟩⟩⟩; try with_reducible rfl))
  exact p
open Venue in
theorem copy [VenueTask] (hx : 0 < X.rk) (hy : 0 < Y.rk)
    (L : Label X.End K) :
    (Slot.right _ Y).lab ((Slot.right _ Y).lab L) =
    (Slot.mid X Y Y).lab ((Slot.right _ Y).lab L) := by
  obtain ⟨V,x,y,d⟩ := twoColors (p := 3) (q := 3) hx hy
  have := fin3
  apply ((Venue.Patch.join ((Venue.Patch.join (x 0) (y 0) (by exact (fun i j => d.left i j) 0 0))) (y 1) (by exact (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j a => d.right.right i j a) 0 1 this.left⟩))).incl.lab_inj V.pos
  (focus (rewrite [← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.right, ← Slot.comp_lab, Patch.mid, ← Slot.comp_lab, Patch.right]; rotate_left; exact (fun i j => d.left i j) 0 1; exact (fun i j a => d.right.right i j a) 0 1 this.left; try with_reducible rfl))

theorem meanDist_zero {L M : Label X.End K} (h : L.Commutes M) :
    meanDist L M = 0 ↔ L = M := by
  have eq : (L.pair M).map Prod.fst = (L.pair M).map Prod.snd ↔ L = M := by
    rw [← Label.fst, ← Label.snd, fst_pair h, snd_pair h]
  rw [meanDist, integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg), ae_prob,
    ← eq, map_eq_map _ measurable_fst measurable_snd]
  · simp [EventuallyEq]
  · exact (continuous_fst.dist continuous_snd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
variable [UPTheory]
  {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {F : (UP U (fun _ => C)).Map D} [F.Total] [F.PP] [F.LengthPreserving] [F.Sym]
section convergence
variable {x y : F.UPLink} {l m n : ∀ i, Label (x.src i).End K} {L M N : Label x.tgt.End K}

lemma place {s t} (p : Placed x y s t) (a : x.Lim l L) :
    y.Lim (fun i => (s i).lab (l i)) (t.lab L) := by
  refine .of_cut_closed (.of_forall fun _ => rfl) rfl (fun A h => ?_)
  simp only [Slot.cut_lab]
  rw [(p.cut (x.cut_self (.of_forall fun i => (l i).cut_le_full A))).eq]
  exact t.cut_mono (a.cut_closed h)

lemma prod (a : x.Lim l L) (b : x.Lim m M) (c : x.Lim n N)
    (p : ∀ᶠ i in U, IsProd (l i) (m i) (n i)) : IsProd L M N := by
  have q := p.mono fun _ h => h.commutes
  have r := a.commutes b q
  refine ⟨_, fst_pair r, snd_pair r, ?_⟩
  exact ((((a.pair b q).map continuous_mul).congr (p.mono fun i h =>
    .of_eq (h.map_eq (fst_pair h.commutes) (snd_pair h.commutes))) (.refl _)).same c).eq

lemma dist_lim {X : ι → C.Ob} {l m : ∀ i, Label (X i).End K}
    (hx : 0 < x.tgt.rk) (a : x.Lim l L) (b : x.Lim m M)
    (p : ∀ᶠ i in U, (l i).Commutes (m i)) :
    Tendsto (fun i => meanDist (l i) (m i)) U (𝓝 (meanDist L M)) := by
  have w := (a.pair b p).weakLimit.integral_compact (continuous_fst.dist continuous_snd)
  simp only [meanDist, Label.prob, Label.law_univ, Ob.Hom.rr_one, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (Ob.rk_nonneg _), smul_eq_mul]
  have rk : Tendsto (fun i => (X i).rk) U (𝓝 x.tgt.rk) :=
    x.rk.congr' (a.src.mono fun _ h => congrArg _ h)
  exact (rk.inv₀ hx.ne').mul w

lemma dist_lim_zero {X : ι → C.Ob} {l m : ∀ i, Label (X i).End K}
    (hx : 0 < x.tgt.rk) (a : x.Lim l L) (b : x.Lim m M)
    (p : ∀ᶠ i in U, (l i).Commutes (m i)) (e : L = M) :
    Tendsto (fun i => meanDist (l i) (m i)) U (𝓝 0) := by
  rw [← (meanDist_zero (a.commutes b p)).mpr e]
  exact dist_lim hx a b p

lemma splits (a : x.Lim l L)
    {z : ∀ i, Label (x.src i * x.src i).End K} {Z : Label (x.tgt*x.tgt).End K}
    (b : (x*x).Lim z Z) (p : ∀ᶠ i in U, (z i).Splits (l i)) : Z.Splits L := by
  simp only [Slot.splits] at p ⊢
  exact prod (place (Placed.right x x) a) b (place (Placed.left x x) a) p
end convergence
variable [Splitting C]
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Map.UPLink in
lemma via_summand {ε : ι → ℝ} (he : Tendsto ε U (𝓝 0))
    (x : F.UPLink) (hx : 0 < x.tgt.rk)
    {l : ∀ i, Label (x.src i * x.src i).End K} {L : Label (x.tgt*x.tgt).End K}
    (a : (x*x).Lim l L)
    (Y : ι → C.Ob) (f : ι → C.Arr) (z : ∀ i, Label (Y i * Y i).End K)
    (h : ∀ᶠ i in U, ((Sheet.Arr.On (f i) (Y i) (x.src i))) ∧ (f i).Mono ∧
      (1-ε i)*(x.src i).rk ≤ (Y i).rk ∧ (z i).Intertwines (l i) (f i * f i) ∧
      (z i).IsCocycle) :
    ∃ M, L.Splits M := by
  have cut := x.cut_self (A := fun i => (f i).im) (h.mono fun i t => t.1.tgt ▸ (f i).im_le_full)
  have full : x.cut (fun i => (f i).im) = x.tgt.id.im := by
    have le := le_of_tendsto_of_tendsto ((he.const_sub 1).mul x.rk) cut.len (by
      filter_upwards [h] with i hi
      change _ ≤ len (f i)
      rw [hi.2.1.len_eq, hi.1.src]
      exact hi.2.2.1)
    rw [sub_zero, one_mul] at le
    rw [Ob.im_id]
    exact eq_of_len cut.le_full le
  have e : ∃ y : F.UPLink, y.src = Y ∧ y.tgt = x.tgt ∧ y.Arr x f x.tgt.id :=
    x.exists_mono (h.mono fun _ t => t.1) (by exact Arr.on_iff.mpr ⟨Ob.src_id x.tgt, Ob.tgt_id x.tgt⟩) (h.mono fun _ t => t.2.1) (by exact Arr.Iso.mono (Ob.iso_id x.tgt)) full
  let y := select e
  have t : y.Arr x f x.tgt.id := select_spec e
  have b : (y*y).Lim z L := by
    have u := t.mul t
    rw [← Ob.id_mul] at u
    exact a.of_mono u (h.mono fun _ t => t.2.2.2.1) L.intertwines_id (by exact Arr.Iso.mono (Ob.iso_id (x.tgt * x.tgt)))
  let m := fun i => Classical.epsilon fun M => (z i).Splits M
  have p : ∀ᶠ i in U, (z i).Splits (m i) := by
    filter_upwards [h, y.rk.eventually_const_lt hx] with i hi pos
    exact Classical.epsilon_spec (Splitting.splits pos _ hi.2.2.2.2)
  exact ⟨_, splits (y.lim_label (.of_forall fun _ => rfl) m) b p⟩

lemma pick_ae {α : ι → Type*} [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop}
    (h : ∀ᶠ i in U, ∃ x, p i x) : ∃ x : ∀ i, α i, ∀ᶠ i in U, p i (x i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

lemma use_corrected {ε : ι → ℝ} (he : Tendsto ε U (𝓝 0))
    (b h : F.UPLink) (hb : 0 < b.tgt.rk) (hh : 0 < h.tgt.rk)
    {l : ∀ i, Label (pairHost (b.src i) (h.src i)).End K}
    {L : Label (b.tgt*b.tgt).End K}
    (lim : (b*b*(b*(h*h))).Lim l ((Slot.right _ (colHost b.tgt h.tgt)).lab L))
    (p : ∀ᶠ i in U, Corrected (ε i) (l i)) :
    ∃ M, L.Splits M := by
  unfold Corrected at p
  obtain ⟨z,p⟩ := pick_ae p
  rw [eventually_and,eventually_and] at p
  obtain ⟨comm,q,g⟩ := p
  obtain ⟨Y,g⟩ := pick_ae g
  obtain ⟨f,g⟩ := pick_ae g
  obtain ⟨w,g⟩ := pick_ae g
  obtain ⟨Z,a⟩ := (b*b).exists_lim_compact (.of_forall fun _ => rfl) z
  have pos : 0 < (b*b*(b*(h*h))).tgt.rk := by
    simp only [Map.UPLink.tgt_mul, Ob.rk_mul]
    positivity
  have t := place (Placed.right _ (b*(h*h))) a
  have d := le_of_tendsto_of_tendsto (dist_lim pos t lim comm) he q
  have e : Z = L := (Slot.right _ _).lab_inj pos <|
    (meanDist_zero (t.commutes lim comm)).mp (le_antisymm d (integral_nonneg fun _ => dist_nonneg))
  rw [e] at a
  exact via_summand he b hb a Y f w g

lemma defect_lim [VenueTask]
    (b h : F.UPLink) (hb : 0 < b.tgt.rk) (hh : 0 < h.tgt.rk)
    {l : ∀ i, Label (pairHost (b.src i) (h.src i)).End K}
    {L : Label (b.tgt*b.tgt).End K}
    (lim : (b*b*(b*(h*h))).Lim l ((Slot.right _ (colHost b.tgt h.tgt)).lab L))
    (p : ∀ᶠ i in U, rectComm (l i)) :
    Tendsto (fun i => defect (l i)) U (𝓝 0) := by
  let y := b*(h*h)
  have hx : 0 < (b*b).tgt.rk := by simpa [Ob.rk_mul] using mul_pos hb hb
  have hy : 0 < y.tgt.rk := by simpa [y,Ob.rk_mul] using mul_pos hb (mul_pos hh hh)
  have pos : 0 < (b*b*y*y).tgt.rk := by simpa [Ob.rk_mul] using mul_pos (mul_pos hx hy) hy
  have r := place (Placed.right _ y) lim
  have s := place (Placed.mid (b*b) y y) lim
  simp only [defect]
  exact dist_lim_zero
    (l := fun i => (Slot.right _ (colHost (b.src i) (h.src i))).lab (l i))
    (m := fun i => (Slot.mid _ (colHost (b.src i) (h.src i)) _).lab (l i))
    pos r s p (copy hx hy L)
end Exec
open Exec

theorem executeTask [UPTheory] [CorrectTask] [VenueTask] : ExecuteTask where
  execute := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ split tail
      K _ _ _ _ _ _ align b h hb hh L hL T hT lim
    have lim' : (b*b*(b*(h*h))).Lim (fun i => link (T i))
        ((Slot.right _ (colHost b.tgt h.tgt)).lab L) := by
      rw [← link_right hb hh hL]
      have a := place (Placed.test₁ b h) lim
      have c := place (Placed.test₂ b h) lim
      exact (a.pair c (.of_forall fun i => (hT i).col)).map
        (continuous_fst.mul continuous_snd.inv)
    have each (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in U, Corrected ε (link (T i)) := by
      obtain ⟨δ,d,k⟩ := CorrectTask.correct C tail K align ε hε
      have ok := ((b.rk.eventually_const_lt hb).and (h.rk.eventually_const_lt hh)).mono
        (fun i t => k t.1 t.2 (T i) (hT i))
      rw [eventually_and] at ok
      have small := (defect_lim b h hb hh lim' ok.1).eventually_le_const d
      filter_upwards [small,ok.2] with i e g using g e
    obtain ⟨n,hn,p⟩ := FreeUl.diagonal fun m => each (1 / ((m:ℝ)+1)) (by positivity)
    exact use_corrected (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn) b h hb hh lim' p
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C08.Split.Fitting.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

class FittingTask : Prop where
  decode {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] (char : ℚ →+* (1 : C.Ob).End)
    {X : C.Ob} (d : X.End)
    {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (n : I ↪ ℕ) :
    ∃ P : Label X.End I,
      (∀ i, (d - ↑(n i)).arr.ker ≤ P.cut {i}) ∧
      ∀ {Y : C.Ob} (s : Slot X Y) (g : Y.End), Commute (s.op d) g →
        ∀ A, Commute (s.op (P.event A)) g
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.FittingOp.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Fitting
open Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {C : Sheet} {X : C.Ob}
section
variable {f g : X.End}

theorem ker_stable (h : Commute f g) : g.arr.map f.arr.ker ≤ f.arr.ker := by
  (focus (rewrite [Arr.map_le_iff_le_comap, ← ker_comp, ← Hom.arr_mul, h.eq, Hom.arr_mul]; rotate_left; exact Eq.trans (Hom.tgt_arr g) (Eq.symm (Hom.src_arr f)); exact le_trans (ker_le_full f.arr) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ g.arr.src.full) (Hom.src_arr f)) (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr g))) (le_refl X.full)); try with_reducible rfl))
  exact ker_le_ker_comp ..

theorem im_stable (h : Commute f g) : g.arr.map f.arr.im ≤ f.arr.im := by
  rw [← im_comp, ← Hom.arr_mul, ← h.eq, Hom.arr_mul]
  exact im_comp_le_im ..

theorem ker_pow_mono (f : X.End) : Monotone fun n : ℕ => (f ^ n).arr.ker :=
  monotone_nat_of_le_succ fun n => by
    rw [pow_succ', Hom.arr_mul]; exact ker_le_ker_comp ..

theorem im_pow_anti (f : X.End) : Antitone fun n : ℕ => (f ^ n).arr.im :=
  antitone_nat_of_succ_le fun n => by
    rw [pow_succ, Hom.arr_mul]; exact im_comp_le_im ..
end
variable (f : X.End)

def nil : C.Cut := ⨆ n : ℕ, (f ^ n).arr.ker

def stable : C.Cut := ⨅ n : ℕ, (f ^ n).arr.im

def nilProj : X.End := ⟨X.project (nil f) (stable f), by exact on_iff.mpr ⟨src_project X (nil f) (stable f), tgt_project X (nil f) (stable f)⟩⟩
variable [C.Length] [C.Complete]

theorem tendsto_ker : Tendsto (fun n : ℕ => (f ^ n).arr.ker) atTop (𝓝 (nil f)) :=
  tendsto_atTop_ciSup (ker_pow_mono f)
    ⟨X.full, by rintro _ ⟨n, rfl⟩; exact le_trans (ker_le_full (f ^ n).arr) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.src_arr (f ^ n))) (le_refl X.full))⟩

theorem tendsto_im : Tendsto (fun n : ℕ => (f ^ n).arr.im) atTop (𝓝 (stable f)) :=
  tendsto_atTop_ciInf (im_pow_anti f) ⟨⊥, fun _ _ => bot_le⟩

theorem nil_le_full : nil f ≤ X.full :=
  le_of_tendsto' (tendsto_ker f) fun _ => by (expose_names; exact le_trans (ker_le_full (f ^ x).arr) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.src_arr (f ^ x))) (le_refl X.full)))

theorem stable_le_full : stable f ≤ X.full :=
  le_of_tendsto' (tendsto_im f) fun _ => by (expose_names; exact le_trans (im_le_full (f ^ x).arr) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.tgt_arr (f ^ x))) (le_refl X.full)))

theorem ker_le_nil : f.arr.ker ≤ nil f := by
  simpa only [pow_one] using ge_of_tendsto (tendsto_ker f)
    ((eventually_ge_atTop 1).mono fun _ h => ker_pow_mono f h)

theorem lengths : len (stable f) + len (nil f) = len X.full := by
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_im f).len.add (tendsto_ker f).len) tendsto_const_nhds
    (.of_forall fun n => by
      have h := (f ^ n).arr.len_map_add (show X.full ≤ _ by exact Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr (f ^ n))) (le_refl X.full))
      rw [map_full (by exact Hom.src_arr (f ^ n)), inf_eq_right.mpr (by exact le_trans (ker_le_full (f ^ n).arr) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.src_arr (f ^ n))) (le_refl X.full)))] at h
      exact h)

theorem disjoint : Disjoint (nil f) (stable f) := by
  have e : len (stable f) + len (stable f ⊓ nil f) = len (stable f) := by
    have t : Tendsto (fun n : ℕ => n+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
    exact tendsto_nhds_unique_of_eventuallyEq
      ((((tendsto_im f).len).comp t).add ((tendsto_im f).inf_nhds (tendsto_ker f)).len)
      (tendsto_im f).len (.of_forall fun n => by
        change len (f ^ (n+n)).arr.im + _ = _
        rw [pow_add, Hom.arr_mul, im_comp]
        exact Arr.len_map_add _ (by exact le_trans (im_le_full (f ^ n).arr) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (f ^ n).arr.src.full) (Hom.tgt_arr (f ^ n))) (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr (f ^ n)))) (le_refl X.full))))
  rw [add_eq_left] at e
  apply Disjoint.symm
  rw [disjoint_iff]
  exact (eq_of_len_eq bot_le (e.trans Cut.len_bot.symm).symm).symm

theorem sup : nil f ⊔ stable f = X.full := by
  apply eq_of_len_eq (by exact sup_le (nil_le_full f) (stable_le_full f))
  simpa only [(disjoint f).eq_bot, Cut.len_bot, zero_add, ← lengths f]
    using (len_val (nil f) (stable f)).trans (add_comm ..)

theorem isProj : (nilProj f).arr.ProjOn X (nil f) :=
  projOn_project (disjoint f) (sup f)

theorem ker : (nilProj f).arr.ker = stable f :=
  ker_project (disjoint f) (sup f)

theorem idem : IsIdempotentElem (nilProj f) :=
  Hom.ext (proj_iff.mp (isProj f).toProj).2

theorem commute {g : X.End} (h : Commute f g) : Commute (nilProj f) g := by
  apply Commute.symm
  apply Hom.ext
  rw [Hom.arr_mul, Hom.arr_mul, (isProj f).toProj.intertwine_iff (isProj f).toProj g.on,
    (isProj f).im, ker]
  constructor
  · exact le_of_tendsto_of_tendsto'
      ((g.arr.continuous_map.tendsto _).comp (tendsto_ker f)) (tendsto_ker f)
      (fun _ => ker_stable (h.pow_left _))
  · exact le_of_tendsto_of_tendsto'
      ((g.arr.continuous_map.tendsto _).comp (tendsto_im f)) (tendsto_im f)
      (fun _ => im_stable (h.pow_left _))

theorem le_stable {g : X.End} (h : Commute f g) (hu : IsUnit (g - f)) :
    g.arr.ker ≤ stable f := by
  have hb : (g - f).arr.ker = ⊥ := by
    obtain ⟨u, e⟩ := hu.exists_left_inv
    apply bot_unique
    refine (ker_le_ker_comp u.arr _).trans ?_
    rw [← Hom.arr_mul, e]
    simp
  have hd : g.arr.ker ⊓ f.arr.ker = ⊥ :=
    bot_unique ((le_ker_sub ..).trans hb.le)
  have he : f.arr.map g.arr.ker = g.arr.ker := by
    apply eq_of_len_eq (ker_stable h.symm)
    have h := f.arr.len_map_add (show g.arr.ker ≤ _ by exact le_trans (ker_le_full g.arr) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ f.arr.src.full) (Hom.src_arr g)) (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr f))) (le_refl X.full)))
    rwa [hd, Cut.len_bot, add_zero] at h
  apply ge_of_tendsto' (tendsto_im f)
  intro n
  induction n with
  | zero => rw [pow_zero, Hom.arr_one, im_id]; exact le_trans (ker_le_full g.arr) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.src_arr g)) (le_refl X.full))
  | succ n ih =>
    rw [pow_succ', Hom.arr_mul, im_comp, ← he]
    exact f.arr.map_mono ih
section Slot
variable [C.Tensor] [C.Rectangle] [C.ProductLength] {Y : C.Ob}

theorem natural (s : Slot X Y) : s.op (nilProj f) = nilProj (s.op f) := by
  have := ProductLength.flatRects (C := C)
  have c := s.uniformContinuous_cut.continuous
  have hn : s.cut (nil f) = nil (s.op f) :=
    tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp (tendsto_ker f))
      (tendsto_ker (s.op f)) (.of_forall fun n => by rw [Function.comp_apply,
        Slot.cut_ker, map_pow])
  have hs : s.cut (stable f) = stable (s.op f) :=
    tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp (tendsto_im f))
      (tendsto_im (s.op f)) (.of_forall fun n => by rw [Function.comp_apply,
        Slot.cut_im, map_pow])
  apply Hom.ext
  refine Proj.uniq (proj_iff.mpr ⟨(s.op (nilProj f)).on,
    congrArg Hom.arr ((idem f).map s.op)⟩) (isProj (s.op f)).toProj ?_ ?_
  · rw [← Slot.cut_im, (isProj f).im, hn, (isProj _).im]
  · rw [← Slot.cut_ker, ker, ker, hs]
end Slot
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Fitting
end
end
end

-- C08.Split.FittingBuild.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Fitting
open Sheet Label
section
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Complete] {X : C.Ob}
  {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]

private theorem run (char : ℚ →+* (1 : C.Ob).End)
    (d : X.End) (n : I ↪ ℕ) :
    ∃ P : Label X.End I,
      (∀ i, (d - ↑(n i)).arr.ker ≤ P.cut {i}) ∧
      ∀ {Y : C.Ob} (s : Slot X Y) (g : Y.End), Commute (s.op d) g →
        ∀ A, Commute (s.op (P.event A)) g := by
  classical
  let f (i : I) := d - ↑(n i)
  have c (i j) : Commute (f i) (f j) :=
    ((Commute.refl d).sub_right (Nat.cast_commute ..).symm).sub_left (Nat.cast_commute ..)
  obtain ⟨B, e⟩ := exists_bit (fun i => nilProj (f i)) (fun i => idem _)
    (fun i j _ => commute _ (commute _ (c j i)).symm)
  let dec (x : I → Bool) := Classical.epsilon (fun i => x i = true)
  refine ⟨B.map dec, ?_, ?_⟩
  · intro i
    let A (j : I) := if j = i then bit j else (bit j)ᶜ
    have hi (j : I) : (f i).arr.ker ≤ B.cut (A j) := by
      unfold A
      split
      · next h =>
          subst j
          rw [cut, proj, e, (isProj (f i)).im]
          exact ker_le_nil _
      · next h =>
          rw [← ker_proj _ (measurableSet_bit _), proj, e, ker]
          apply le_stable _ (c j i)
          let s : Slot (1 : C.Ob) X :=
            (Slot.ofEq (one_mul _)).comp (Slot.right _ X)
          have u : IsUnit ((n j : ℚ) - (n i : ℚ)) :=
            isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast n.injective.ne h))
          unfold f
          rw [sub_sub_sub_cancel_left]
          simpa only [Base.map_sub, map_natCast] using (u.map char).map s.op
    have all (t : Finset I) : (f i).arr.ker ≤ B.cut (⋂ j ∈ t, A j) := by
      induction t using Finset.induction_on with
      | empty =>
        simpa using (f i).arr.ker_le_full
      | insert j _ _ ih =>
        rw [Finset.set_biInter_insert, cut_inter _ .of_discrete .of_discrete]
        exact le_inf (hi j) ih
    rw [cut_map _ (measurable_of_finite dec) (measurableSet_singleton _)]
    refine (all Finset.univ).trans (B.cut_mono .of_discrete ?_)
    intro x hx
    have h j : x ∈ A j := Set.mem_iInter₂.mp hx j (Finset.mem_univ _)
    change dec x = i
    by_contra hne
    have pos : x ∈ bit i := by simpa [A] using h i
    have neg := h (dec x)
    simp only [A, ite_eq_right hne] at neg
    exact neg (Classical.epsilon_spec (p := fun i => x i = true) ⟨i, pos⟩)
  · intro Y s g hg A
    obtain ⟨t, ht⟩ := B.event_map_mem dec A
    rw [← ht, ← Slot.event_lab]
    refine (s.lab B).event_induction gen_bit (Commute · g) ?_ (.zero_left _)
      (fun _ h => (Commute.one_left g).sub_left h)
      (fun _ _ h k => h.mul_left k) ?_ t
    · exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    · rintro _ ⟨i, rfl⟩
      rw [Slot.event_lab, e, natural]
      apply commute
      simp only [f, Base.map_sub, map_natCast]
      exact hg.sub_left (Nat.cast_commute ..)
end

theorem build : FittingTask where
  decode := by
    intros
    apply run
    assumption
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Fitting
end
end

-- C08.Split.Exact.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet C08.Approx

def EpiLift (C : Sheet) [C.Tensor] [C.Length] : Prop :=
  ∀ f : C.Arr, f.Epi →
  ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ ((Sheet.Arr.On g (f.tgt * S) (f.src * S))) ∧
    (Sheet.Arr.comp ((f * S.id)) g) = (f.tgt * S).id

def ColComm {C : Sheet} [C.Tensor] [C.Rectangle] {B H : C.Ob}
    (d : (B * B * H).End) : Prop :=
  Commute ((Slot.test₁ B H).op d) ((Slot.test₂ B H).op d)

def ExactComm (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Prop :=
  ∀ (G : Type) [MetricSpace G] [CompactSpace G] [Group G], Bi G →
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (I : Type) [Fintype I] [Nonempty I], ∃ α : ℝ, 0 < α ∧
  ∀ (X : C.Ob) (p : I → (X * X).End) (k : I → G),
    0 < X.rk → CompleteOrthogonalIdempotents p → Flat δ α X p k →
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (n : J ↪ ℕ) (v : J → G)
    (S H : C.Ob) (d : (X * S * (X * S) * H).End),
    S.rk = 1 ∧ H.rk = 1 ∧ Reads ε X p k n v S H d ∧
    ColComm d ∧ ColComm ((Slot.revTest _ _).op d)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Install.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

class InstallTask [UPTheory] : Prop where
  install
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    (char : ℚ →+* (1 : C.Ob).End)
    (epiLift : EpiLift C)
    (exactComm : ExactComm C)
    (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (bi : Bi K)
    (X : F.UPLink) (hX : 0 < X.tgt.rk)
    (L : Label (X.tgt * X.tgt).End K) (hL : L.IsCocycle) :
    ∃ S A H : F.UPLink, 0 < S.tgt.rk ∧ 0 < A.tgt.rk ∧ 0 < H.tgt.rk ∧
    let B := X * S * A
    ∃ T : ∀ i, Label (B.src i * B.src i * H.src i).End K,
      (∀ i, Test (T i)) ∧
      (B * B * H).Lim T ((Slot.ampTest (X.tgt * S.tgt) A.tgt H.tgt).lab
        ((Slot.amp X.tgt S.tgt).lab L))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Lift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

class LiftTask [UPTheory] : Prop where
  lift
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    (char : ℚ →+* (1 : C.Ob).End)
    (epiLift : EpiLift C)
    (X : F.UPLink)
    {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (P : Label (X.tgt * X.tgt).End I) :
    ∃ (S : F.UPLink), (∀ i, (S.src i).rk = 1) ∧
    ∃ Q : ∀ i, Label ((X * S * (X * S)).src i).End I,
      ∀ A, (X * S * (X * S)).Arr (X * S * (X * S)) (fun i => (Q i).proj A)
        (((Slot.amp X.tgt S.tgt).lab P).proj A)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Read.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet C08.Approx Conjectures.Bsd.SeedC03.HeckeWeil.AR

class ReadTask : Prop where
  read (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] (char : ℚ →+* (1 : C.Ob).End)
    (exactComm : ExactComm C)
    (K : Type) [MetricSpace K] [CompactSpace K] [Group K]
    [MeasurableSpace K] [BorelSpace K] (bi : Bi K)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I],
    ∃ α : ℝ, 0 < α ∧
    ∀ (X : C.Ob) (P : Label (X * X).End I) (k : I → K),
    0 < X.rk → Flat δ α X (fun i => P.event {i}) k →
    ∃ (S H : C.Ob) (T : Label (X * S * (X * S) * H).End K),
      S.rk = 1 ∧ H.rk = 1 ∧ Test T ∧
      ∀ O, MeasurableSet O →
        gap (T.cut O)
          ((Slot.ampTest X S H).cut (P.cut {i | ∃ y ∈ O, dist (k i) y ≤ ε})) ≤
            ε * (X * S * (X * S) * H).rk
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.InstallBuild.lean
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open C08.Approx Sheet Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Install
universe u
variable {K : Type} [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem mesh {r : ℝ} (hr : 0 < r) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (_ : MeasurableSpace I) (_ : MeasurableSingletonClass I)
      (q : K → I) (k : I → K), Measurable q ∧ ∀ x, dist x (k (q x)) ≤ r := by
  classical
  obtain ⟨s,_,fin,c⟩ := isCompact_univ.finite_cover_balls hr (X := K)
  have h (x : K) : ∃ i : s, dist x i.val < r := by simpa using c (Set.mem_univ x)
  let := fin.fintype
  have : Nonempty s := ⟨(h 1).choose⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat s
  have e (x : K) : ∃ n, dist x (f n).val < r := sur.exists.mp (h x)
  refine ⟨s, inferInstance, inferInstance, inferInstance, inferInstance,
    f ∘ (fun x => Nat.find (e x)), Subtype.val,
    (measurable_of_countable f).comp (measurable_find e fun _ => ?_),
    fun x => (Nat.find_spec (e x)).le⟩
  exact Metric.isOpen_ball.measurableSet
variable [UPTheory]
  {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
  {F : (UP U (fun _ => C)).Map D} [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
variable {δ α r : ℝ} {I : Type} [Fintype I] {k : I → K}

theorem len_bound {x : F.UPLink} (hx : 0 < α * x.tgt.rk)
    {a} {f : x.tgt.End} (e : f = 0) (t : x.Arr x a f.arr) :
    ∀ᶠ i in (U : Filter ι), len (a i) ≤ α * (x.src i).rk := by
  rw [e] at t
  exact (t.len.eventually_lt (x.rk.const_mul α) (by simpa using hx)).mono fun _ => le_of_lt

theorem comm_bound {x : F.UPLink} (hx : 0 < α * x.tgt.rk)
    {a b} {f g : x.tgt.End} (t : x.Arr x a f.arr) (s : x.Arr x b g.arr) (e : Commute f g) :
    ∀ᶠ i in (U : Filter ι), len ((Sheet.Arr.comp (a i) (b i)) - (Sheet.Arr.comp (b i) (a i))) ≤ α * (x.src i).rk :=
  len_bound hx (sub_eq_zero.mpr e) ((t.comp s).sub (s.comp t))

theorem badTriple (bi : Bi K) (hr : 3*r ≤ δ)
    (S : I → Set K) (hS : ∀ i, MeasurableSet (S i)) (hs : ∀ i, ∀ x ∈ S i, dist x (k i) ≤ r)
    {Y : D.Ob} {L M N : Label Y.End K} (p : Label.IsProd L M N)
    (i j l : I) (h : δ < dist (k i * k j) (k l)) :
    L.event (S i) * (M.event (S j) * N.event (S l)) = 0 := by
  obtain ⟨J,rfl,rfl,rfl⟩ := p
  rw [Label.fst, Label.snd, J.event_map measurable_fst (hS i),
    J.event_map measurable_snd (hS j), J.event_map measurable_mul (hS l),
    ← J.event_inter (measurable_snd (hS j)) (measurable_mul (hS l))]
  apply J.event_ortho
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ hx ⟨hy,hz⟩
  have t := dist_triangle4 (k i * k j) (x * k j) (x * y) (k l)
  rw [bi.right, bi.left, dist_comm _ x, dist_comm _ y] at t
  linarith [hs i x hx, hs j y hy, hs l (x*y) hz]

theorem mid_formula (X : C.Ob) (f : (X*X).End) :
    ((Slot.mid X X X).op f).arr =
      (Sheet.Arr.comp (X.id * X.swap X) ((Sheet.Arr.comp (f.arr * X.id) (X.id * X.swap X)))) := by
  have e : X.id.inv = X.id := X.iso_id.inv_eq_of_right rfl (by simp)
  (focus (rewrite [Slot.mid, Slot.comp_op, Slot.arr_ofIso_op, Slot.arr_right_op, X.iso_id.inv_mul, e, Ob.inv_swap]; rotate_left; exact Ob.iso_swap X X; try with_reducible rfl))

theorem flat (bi : Bi K) (hr : 3*r ≤ δ) (ha : 0 < α)
    (S : I → Set K) (hS : ∀ i, MeasurableSet (S i)) (hs : ∀ i, ∀ x ∈ S i, dist x (k i) ≤ r)
    (x : F.UPLink) (hx : 0 < x.tgt.rk)
    (L : Label (x.tgt * x.tgt).End K) (hL : L.IsCocycle)
    (p : ∀ i, I → (x.src i * x.src i).End)
    (hp : ∀ j, Tracks (x*x) (fun i => p i j) (L.event (S j))) :
    ∀ᶠ i in (U : Filter ι), Flat δ α (x.src i) (p i) k := by
  rw [Label.IsCocycle, Slot.triangle] at hL
  have rk : 0 < α * (x*x*x).tgt.rk := by
    change 0 < α * (x.tgt * x.tgt * x.tgt).rk
    rw [Ob.rk_mul, Ob.rk_mul]
    exact mul_pos ha (mul_pos (mul_pos hx hx) hx)
  have event {s t} (z : Placed (x*x) (x*x*x) s t) (j : I) :
      (x*x*x).Arr (x*x*x) (fun i => ((s i).op (p i j)).arr) ((t.lab L).event (S j)).arr := by
    erw [Slot.event_lab]
    exact (z.op (hp j)).arr
  have last : Placed (x*x) (x*x*x) (fun i => Slot.last _ _ _) (Slot.last _ _ _) :=
    (Placed.ofEq (mul_assoc x x x).symm).comp (Placed.left x (x*x))
  have a := event (Placed.right (x*x) x)
  have b := event last
  have c := event (Placed.mid x x x)
  have last_formula (Y : C.Ob) (f : (Y*Y).End) :
      ((Slot.last Y Y Y).op f).arr = Y.id * f.arr := by simp [Slot.last]
  change ∀ j, (x*x*x).Arr _ (fun i =>
    ((Slot.last (x.src i) _ _).op (p i j)).arr) _ at b
  change ∀ j, (x*x*x).Arr _ (fun i =>
    ((Slot.mid _ (x.src i) _).op (p i j)).arr) _ at c
  simp only [last_formula] at b
  simp only [mid_formula] at c
  unfold Flat
  simp only [eventually_and, eventually_all]
  refine ⟨fun i j => comm_bound rk (a i) (b j) (hL.commutes _ _),
    fun i j => comm_bound rk (a i) (c j) (hL.commutes_left _ _),
    fun i j => comm_bound rk (b i) (c j) (hL.commutes_right _ _),
    fun i j l ht => len_bound rk (badTriple bi hr S hS hs hL i j l ht)
      ((a i).comp ((b j).comp (c l)))⟩
open TopologicalSpace

abbrev Idx := ℕ × ℕ

def rad (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

lemma lim_rad : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def inner (j : Idx) : Set K := (Metric.ball (denseSeq K j.1) (2 * rad j.2))ᶜ

def outer (j : Idx) : Set K := (Metric.ball (denseSeq K j.1) (rad j.2))ᶜ

lemma margin {j : Idx} {x y : K} (h : y ∈ inner j) (d : dist x y ≤ rad j.2) : x ∈ outer j := by
  have t := dist_triangle y x (denseSeq K j.1)
  rw [dist_comm y x] at t
  simp only [inner,outer,Set.mem_compl_iff,Metric.mem_ball,not_lt] at h ⊢
  linarith

lemma detect {A : Set K} (h : IsClosed A) :
    (⋂ j : {j // A ⊆ inner j}, outer j.val) ⊆ A := by
  intro x hx
  by_contra hn
  obtain ⟨ε,e,sub⟩ := Metric.isOpen_iff.mp h.isOpen_compl x hn
  obtain ⟨m,hm⟩ := (lim_rad.eventually_lt_const (show 0 < ε/3 from by positivity)).exists
  obtain ⟨n,d⟩ := (denseRange_denseSeq K).exists_dist_lt x (pos m)
  have g : A ⊆ inner (n,m) := by
    intro y hy hlt
    have hlt' : dist y (denseSeq K n) < 2*rad m := hlt
    exact sub (Metric.mem_ball.mpr (by linarith [dist_triangle_right y x (denseSeq K n)])) hy
  exact Set.mem_iInter.mp hx ⟨_,g⟩ d

lemma of_cut {x : F.UPLink} {T : ∀ i, Label (x.src i).End K} {L : Label x.tgt.End K}
    (h : ∀ j, x.cut (fun i => (T i).cut (inner j)) ≤ L.cut (outer j)) :
    x.Lim T L := by
  refine .of_cut_closed (.of_forall fun _ => rfl) rfl (fun A hc => ?_)
  refine le_trans ?_ (L.cut_mono hc.measurableSet (detect hc))
  apply L.le_cut_iInter (fun _ => Metric.isOpen_ball.measurableSet.compl)
  · exact (x.cut_self (.of_forall fun i => (T i).cut_le_full A)).le_full
  intro j
  exact (x.cut_mono (.of_forall fun i =>
    (T i).cut_mono Metric.isOpen_ball.measurableSet.compl j.property)).trans (h j.val)

structure Candidate (K : Type) [MeasurableSpace K] (X : C.Ob) where
  S : C.Ob
  A : C.Ob
  H : C.Ob
  s : S.rk = 1
  a : A.rk = 1
  h : H.rk = 1
  T : Label (X*S*A*(X*S*A)*H).End K
  t : Test T

instance (X : C.Ob) : Nonempty (Candidate K X) :=
  ⟨1,1,1,Ob.rk_one,Ob.rk_one,Ob.rk_one,Label.const _ 1, by
    constructor <;> simp [TestCol]⟩

def Good {X : C.Ob} (c : Candidate K X) (R : Idx → C.Cut) (n : ℕ) : Prop :=
  ∀ j : Idx, j.1 ≤ n → j.2 ≤ n →
    gap (c.T.cut (inner j))
      ((Slot.ampTest (X*c.S) c.A c.H).cut ((Slot.amp X c.S).cut (R j)))
      ≤ rad n * (X*X).rk

lemma rk_one (x : F.UPLink) (h : ∀ i, (x.src i).rk = 1) : x.tgt.rk = 1 :=
  tendsto_nhds_unique x.rk (by simp_rw [h]; exact tendsto_const_nhds)

def near (k : I → K) (j : Idx) (ε : ℝ) : Set I :=
  {i | ∃ y ∈ inner j, dist (k i) y ≤ ε}

lemma eventual [LiftTask.{u}] [ReadTask] [VenueTask]
    (char : ℚ →+* (1 : C.Ob).End) (epi : EpiLift C) (ac : ExactComm C)
    (bi : Bi K) (x : F.UPLink) (hx : 0 < x.tgt.rk)
    (L : Label (x.tgt * x.tgt).End K) (hL : L.IsCocycle)
    (R : ι → Idx → C.Cut)
    (hR : ∀ j, (x*x).Cut (fun i => R i j) (L.cut (outer j))) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∃ c : Candidate K (x.src i), Good c (R i) n := by
  let ε := rad n / 2
  have e : 0 < ε := half_pos (pos n)
  have lt : ε < 1 := by
    have : rad n ≤ 1 := div_le_self zero_le_one (by simp)
    dsimp [ε]; linarith
  obtain ⟨δ,d,read⟩ := ReadTask.read C char ac K bi ε e lt
  obtain ⟨I,_,_,_,_,q,k,m,b⟩ := mesh (K := K) (lt_min e (show 0 < δ/3 by positivity))
  obtain ⟨α,a,read⟩ := read I
  obtain ⟨s,hs,P,t⟩ := LiftTask.lift C U D F char epi x (L.map q)
  rw [Slot.lab_map _ _ m] at t
  have ps : 0 < s.tgt.rk := by rw [rk_one s hs]; exact one_pos
  have px : 0 < (x*s).tgt.rk := by
    change 0 < (x.tgt * s.tgt).rk
    rw [Ob.rk_mul]; exact mul_pos hx ps
  have hf := flat (k := k) bi (show 3*(δ/3) ≤ δ by linarith) a
    (fun j => q ⁻¹' {j}) (fun _ => m .of_discrete)
    (fun j z hz => by rw [← show q z = j from hz]; exact (le_min_iff.mp (b z)).2)
    (x*s) px _ (amp_cocycle hx ps hL)
    (fun i j => (P i).event {j})
    (fun j => by rw [← Label.event_map _ m .of_discrete]; exact t {j})
  have hg (j : Idx) (hj : j.2 ≤ n) : ∀ᶠ i in (U : Filter ι),
      gap ((P i).cut (near k j ε)) ((Slot.amp (x.src i) (s.src i)).cut (R i j))
        < ε * ((x*x).src i).rk := by
    have ht := (t (near k j ε)).im
    have gt := ht.gap ((Placed.amp x s).cut (hR j))
    apply gt.eventually_lt ((x*x).rk.const_mul ε)
    apply lt_of_eq_of_lt (gap_eq_zero.mpr _) (mul_pos e (by
      change 0 < (x.tgt*x.tgt).rk
      rw [Ob.rk_mul]; exact mul_pos hx hx))
    rw [Label.im_proj, Label.cut_map _ m .of_discrete, ← Slot.cut_lab]
    apply Label.cut_mono _ Metric.isOpen_ball.measurableSet.compl
    rintro z ⟨y,hy,h⟩
    apply margin hy
    have jle : rad n ≤ rad j.2 :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact (dist_triangle z (k (q z)) y).trans ((add_le_add (le_min_iff.mp (b z)).1 h).trans
      (by simpa [ε] using jle))
  have he := eventually_all.mpr (fun j : Fin (n+1) => eventually_all.mpr
    fun l : Fin (n+1) => hg (j,l) (Nat.le_of_lt_succ l.isLt))
  filter_upwards [hf, he, (x*s).rk.eventually_const_lt px] with i flat close p
  let X := x.src i * s.src i
  obtain ⟨A,H,T,hA,hH,test,err⟩ := read X (P i) k p flat
  refine ⟨⟨s.src i,A,H,hs i,hA,hH,T,test⟩, ?_⟩
  have rx : (X*X).rk = ((x*x).src i).rk := by simp [X, Ob.rk_mul, hs]
  have pos : 0 < (X*X).rk := by rw [Ob.rk_mul]; exact mul_pos p p
  have ry : (X*A*(X*A)*H).rk = (X*X).rk := by simp [Ob.rk_mul,hA,hH]
  intro j j₁ j₂
  let σ := Slot.ampTest X A H
  let Y := (Slot.amp (x.src i) (s.src i)).cut (R i j)
  let Z := (P i).cut (near k j ε)
  have d' : gap (σ.cut Z) (σ.cut Y) ≤ ε * ((x*x).src i).rk := by
    (focus (rewrite [σ.gap_cut, ry, div_self pos.ne', mul_one]; rotate_left; exact Eq.mpr (congrArg (LE.le Z) (Eq.trans (congrArg (fun x => x.full) (mul_assoc (x.src i) (s.src i) X)) (Eq.symm (congrArg (fun x => x.full) (Eq.trans (congrFun (Map.UPLink.src_mul (x * s) (x * s)) i) (Eq.trans (Eq.trans (congrArg (fun x_1 => x_1 i * (x * s).src i) (Map.UPLink.src_mul x s)) (congrArg (fun x_1 => (fun i => x.src i * s.src i) i * x_1 i) (Map.UPLink.src_mul x s))) (mul_assoc (x.src i) (s.src i) ((fun i => x.src i * s.src i) i)))))))) (Label.cut_le_full (P i) (near k j ε)); exact Slot.cut_le_full (Slot.amp (x.src i) (s.src i)) (R i j); try with_reducible rfl))
    exact (close ⟨_,Nat.lt_succ_of_le j₁⟩ ⟨_,Nat.lt_succ_of_le j₂⟩).le
  have u := err (inner j) Metric.isOpen_ball.measurableSet.compl
  rw [ry,rx] at u
  exact (gap_triangle _ (σ.cut Z) (σ.cut Y)).trans ((add_le_add u d').trans
    (by rw [← add_mul, add_halves]; exact le_rfl))
end Install
universe u
open Install in
theorem installTask [UPTheory] [LiftTask.{u}] [ReadTask] [VenueTask] :
    InstallTask.{u} where
  install := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ _ char epi ac
      K _ _ _ _ _ _ bi x hx L hL
    choose R hR using fun j => (x*x).cut_surj (L.cut_le_full (outer j))
    obtain ⟨d,hd,he⟩ := FreeUl.diagonal (eventual char epi ac bi x hx L hL (fun i j => R j i) hR)
    let c := fun i => Classical.epsilon (fun c : Candidate K (x.src i) =>
      Good c (fun j => R j i) (d i))
    have ok := he.mono (fun i h => show Good (c i) _ _ from Classical.epsilon_spec h)
    let s := F.upLink (X := fun i => (c i).S) ⟨1, .of_forall fun i => (c i).s.le⟩
    let a := F.upLink (X := fun i => (c i).A) ⟨1, .of_forall fun i => (c i).a.le⟩
    let h := F.upLink (X := fun i => (c i).H) ⟨1, .of_forall fun i => (c i).h.le⟩
    refine ⟨s,a,h,by rw [rk_one s (fun i => (c i).s)]; exact one_pos,
      by rw [rk_one a (fun i => (c i).a)]; exact one_pos,
      by rw [rk_one h (fun i => (c i).h)]; exact one_pos,
      fun i => (c i).T, fun i => (c i).t, of_cut ?_⟩
    intro j
    let y := x*s*a*(x*s*a)*h
    have ht := y.cut_self (.of_forall fun i => (c i).T.cut_le_full (inner j))
    have hr := (Placed.ampTest (x*s) a h).cut ((Placed.amp x s).cut (hR j))
    have bound := le_of_tendsto_of_tendsto (ht.gap hr) ((lim_rad.comp hd).mul (x*x).rk) (by
      filter_upwards [ok, hd.eventually (eventually_ge_atTop j.1),
        hd.eventually (eventually_ge_atTop j.2)] with i g p q using g j p q)
    rw [zero_mul] at bound
    erw [Slot.cut_lab, Slot.cut_lab]
    exact gap_eq_zero.mp (le_antisymm bound (gap_nonneg _ _))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C06.Label.Finset.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]

theorem event_finset {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R I) (s : Finset I) :
    L.event s = ∑ i ∈ s, L.event {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, event_union_disjoint _
      (measurableSet_singleton _) s.measurableSet (by simpa), Finset.sum_insert hi, ih]

theorem completeOrthogonal [Fintype I] {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R I) : CompleteOrthogonalIdempotents (fun i => L.event {i}) where
  idem i := L.event_idem _
  ortho i j h := L.event_ortho (by simpa)
  complete := by rw [← event_finset, Finset.coe_univ, event_univ]

theorem cut_finset {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    (L : Label X.End I) (s : Finset I) :
    L.cut s = s.sup (fun i => L.cut {i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, cut_union _ (measurableSet_singleton _)
      s.measurableSet, Finset.sup_insert, ih]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
end
end
end
