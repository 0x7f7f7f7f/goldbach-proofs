import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP02OraclePartA2

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP03EngineBase1

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.E01SyntaxAndCapacity`
- `Conjectures.Bsd.OraclePlateProof.B01aScaleField`
- `Conjectures.Bsd.OraclePlateProof.B01bLawCore`
- `Conjectures.Bsd.OraclePlateProof.B02InternalTools`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.E01SyntaxAndCapacity =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim pure-Mathlib foundation for `EllipticRank.Engine` (`PlateBuild.build` delta):
- OAI/NumberTheory/EllipticRank/Engine/Syntax.lean (163 L)
- OAI/NumberTheory/EllipticRank/Engine/Capacity.lean (154 L)

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section E01SyntaxAndCapacity

namespace Conjectures.Bsd.OraclePlateProof.Engine

open Classical Cardinal Function

/-- Base grammar (verbatim `Engine.Alphabet`). -/
structure Alphabet where
  Tag : Type 1
  Target : Type 1
  Coef : Tag → Target → Type
  [group (k : Tag) (a : Target) : AddCommGroup (Coef k a)]
  Sensor : Target → Type 1

instance (s : Alphabet) (k : s.Tag) (a : s.Target) : AddCommGroup (s.Coef k a) := s.group k a

namespace Alphabet

variable (s : Alphabet)

/-- A type large enough to index many things. -/
def Fund : Type 1 :=
  ℕ ⊕ ℝ ⊕ s.Tag ⊕ s.Target ⊕ (Σ k a, s.Coef k a) ⊕ (Σ a, s.Sensor a)

/-- Owns a block of memory. See `Decode`. -/
structure Owner where
  time : ℝ
  level : ℕ
  nonce : ℕ
  handle : s.Fund

/-- Address partitioned by owner. -/
structure Store where
  owner : s.Owner
  localId : s.Fund

/-- A self-embedding of memory. -/
abbrev Socket := s.Store ↪ s.Store

/-- Name of a source. -/
structure Key where
  tag : s.Tag
  time : ℝ
  store : s.Store

/-- Expressions. -/
abbrev Expr (a : s.Target) :=
  Π₀ k : s.Key, s.Coef k.tag a

/-- One test. -/
structure Claim where
  target : s.Target
  sensor : s.Sensor target
  offset : ℝ
  expr : s.Expr target

abbrev Guard := Finset s.Claim
abbrev Board := Finset s.Owner

/-- Action by wiring. -/
abbrev WireMap (a b : s.Target) :=
  ∀ k, s.Coef k a →+ s.Coef k b

variable {s} {a b : s.Target}

abbrev Key.rename (f : s.Socket) (d : ℝ) (k : s.Key) : s.Key :=
  ⟨k.tag, k.time + d, f k.store⟩

theorem Key.rename_inj (f : s.Socket) (d : ℝ) : Function.Injective (rename f d) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp [rename]

theorem Key.mem_range (f : s.Socket) (d : ℝ) (k : s.Key)
    (h : k.store ∈ Set.range f) : ∃ j, Key.rename f d j = k := by
  obtain ⟨j, e⟩ := h
  exact ⟨⟨k.tag, k.time - d, j⟩, by simp [Key.rename, e]⟩

namespace Expr

def map (f : s.WireMap a b) : s.Expr a →+ s.Expr b :=
  DFinsupp.mapRange.addMonoidHom fun k => f k.tag

@[simp] theorem map_apply (f : s.WireMap a b) (x : s.Expr a) (k : s.Key) :
    map f x k = f k.tag (x k) := rfl

def cut (U : Set s.Store) : s.Expr a →+ s.Expr a :=
  DFinsupp.filterAddMonoidHom _ fun k => k.store ∈ U

@[simp] theorem cut_apply (U : Set s.Store) (x : s.Expr a) (k : s.Key) :
    cut U x k = if k.store ∈ U then x k else 0 := rfl

/-- Look inside a socket (no time shift). -/
def peek (f : s.Socket) : s.Expr a →+ s.Expr a where
  toFun x := DFinsupp.comapDomain _ (Key.rename_inj f 0) x
  map_zero' := DFinsupp.ext fun _ => rfl
  map_add' _ _ := DFinsupp.ext fun _ => rfl

@[simp] theorem peek_apply (f : s.Socket) (x : s.Expr a) (k : s.Key) :
    peek f x k = x (Key.rename f 0 k) := rfl

/-- Rename by plugging into a socket, with time shift. -/
def post (f : s.Socket) (d : ℝ) : s.Expr a →+ s.Expr a :=
  DFinsupp.sumAddHom fun k => DFinsupp.singleAddHom (fun i : s.Key => s.Coef i.tag a) (Key.rename f d k)

@[simp] theorem post_single (f : s.Socket) (d : ℝ) (k : s.Key) (x : s.Coef k.tag a) :
    post f d (DFinsupp.single k x : s.Expr a) = DFinsupp.single (Key.rename f d k) x := by
  unfold post; rw [DFinsupp.sumAddHom_single]; rfl

@[simp] theorem post_apply (f : s.Socket) (d : ℝ) (x : s.Expr a) (k : s.Key) :
    post f d x (Key.rename f d k) = x k := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i b x _ _ ih =>
    by_cases h : k = i
    · subst i; simp [ih]
    · simp [ih, DFinsupp.single_eq_of_ne h, DFinsupp.single_eq_of_ne ((Key.rename_inj f d).ne h)]

theorem post_off (f : s.Socket) (d : ℝ) (x : s.Expr a) (k : s.Key)
    (h : k.store ∉ Set.range f) : post f d x k = 0 := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i b x _ _ ih =>
    have : k ≠ Key.rename f d i := fun e => h ⟨i.store, by rw [e]⟩
    simp [ih, DFinsupp.single_eq_of_ne this]

end Expr

/-- An operation uniformly rewriting expressions. -/
abbrev Op (s : Alphabet) := ∀ a, s.Expr a →+ s.Expr a

def post (f : s.Socket) (d : ℝ) : s.Op := fun _ => Expr.post f d
def peek (f : s.Socket) : s.Op := fun _ => Expr.peek f
def cut (U : Set s.Store) : s.Op := fun _ => Expr.cut U

def Op.claim (u : s.Op) (c : s.Claim) : s.Claim := { c with expr := u _ c.expr }
def Op.load (u : s.Op) (g : s.Guard) : s.Guard := g.image (Op.claim u)

def Claim.shift (d : ℝ) (c : s.Claim) : s.Claim := { c with offset := c.offset + d }
def Guard.shift (d : ℝ) (g : s.Guard) : s.Guard := g.image (Claim.shift d)

/-- Post with delay d, also moving observations. -/
def Guard.move (f : s.Socket) (d : ℝ) (g : s.Guard) : s.Guard :=
  Guard.shift d (Op.load (post f d) g)

/-- Instruction for one block of memory. -/
structure Message (s : Alphabet) where
  parents : s.Board
  guard : s.Guard
  tie : Option (Σ (a : s.Target), s.Sensor a × s.Expr a × s.Expr a) := none

/-- The guard on the indicated socket, optionally augmented by an equation
locking a private output to a parent expression. -/
def Message.job (m : Message s) (f : s.Socket) : s.Guard :=
  let g := Op.load (post f 0) m.guard
  match m.tie with
  | none => g
  | some ⟨a, sen, x, y⟩ =>
    g ∪ {⟨a, sen, 0, post f 0 a x - y⟩}

instance : Inhabited (Message s) := ⟨⟨∅, ∅, none⟩⟩

/-! ## Capacity (`EllipticRank/Engine/Capacity.lean`) -/

universe u v

instance : Infinite s.Fund :=
  Infinite.of_injective _ (Sum.inl_injective (α := ℕ))

instance : Infinite s.Store :=
  Infinite.of_injective (fun x : s.Fund => Store.mk ⟨0, 0, 0, x⟩ x) (by intro _ _ e; cases e; rfl)

def Fits (s : Alphabet) (α : Type*) : Prop := Nonempty (α ↪ s.Fund)

namespace Fits

variable {α : Type u} {β : Type v}

theorem fund : s.Fits s.Fund := ⟨.refl _⟩

theorem direct (f : α → s.Fund) (i : Injective f) : s.Fits α := ⟨⟨f, i⟩⟩

theorem inj (f : α → β) (h : s.Fits β) (i : Injective f) : s.Fits α :=
  direct _ ((Classical.choice h).injective.comp i)

theorem surj (f : α → β) (h : s.Fits α) (i : Surjective f) : s.Fits β :=
  inj _ h (injective_surjInv i)

theorem prod (h : s.Fits α) (k : s.Fits β) : s.Fits (α × β) := by
  apply inj _ ?_ ((Classical.choice h).prodMap (Classical.choice k)).injective
  show #(s.Fund × s.Fund) ≤ #s.Fund
  rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk _)]

theorem sigma {γ : α → Type*} (h : s.Fits α) (k : ∀ x, s.Fits (γ x)) :
    s.Fits (Σ x, γ x) :=
  inj (fun p => (p.1, Classical.choice (k p.1) p.2)) (h.prod fund)
    (by
      rintro ⟨x, y⟩ ⟨x', y'⟩ e
      obtain rfl : x = x' := congrArg Prod.fst e
      obtain rfl : y = y' := (Classical.choice (k x)).injective (congrArg Prod.snd e)
      rfl)

theorem list (h : s.Fits α) : s.Fits (List α) := by
  apply inj _ ?_ (List.map_injective_iff.mpr (Classical.choice h).injective)
  show #(List s.Fund) ≤ #s.Fund
  exact (mk_list_le_max _).trans (max_le (aleph0_le_mk _) le_rfl)

theorem option (h : s.Fits α) : s.Fits (Option α) :=
  surj List.head? h.list (by rintro (_ | x); exact ⟨[], rfl⟩; exact ⟨[x], rfl⟩)

theorem finset (h : s.Fits α) : s.Fits (Finset α) :=
  surj List.toFinset h.list (fun x => ⟨x.toList, by simp⟩)

theorem nat : s.Fits ℕ :=
  direct (fun x => Sum.inl x) (by intro _ _ e; cases e; rfl)

theorem real : s.Fits ℝ :=
  direct (fun x => Sum.inr (Sum.inl x)) (by intro _ _ e; cases e; rfl)

theorem tag : s.Fits s.Tag :=
  direct (fun x => Sum.inr (Sum.inr (Sum.inl x))) (by intro _ _ e; cases e; rfl)

theorem target : s.Fits s.Target :=
  direct (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) (by intro _ _ e; cases e; rfl)

theorem coef {k : s.Tag} {a : s.Target} : s.Fits (s.Coef k a) :=
  direct (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, a, x⟩)))))
    (by intro _ _ e; cases e; rfl)

theorem sensor {a : s.Target} : s.Fits (s.Sensor a) :=
  direct (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, x⟩)))))
    (by intro _ _ e; cases e; rfl)

theorem owner : s.Fits s.Owner :=
  inj (fun x => (x.time, x.level, x.nonce, x.handle))
    (real.prod (nat.prod (nat.prod fund))) (by rintro ⟨⟩ ⟨⟩; simp)

theorem store : s.Fits s.Store :=
  inj (fun x => (x.owner, x.localId)) (owner.prod fund) (by rintro ⟨⟩ ⟨⟩; simp)

theorem key : s.Fits s.Key :=
  inj (fun x => (x.tag, x.time, x.store)) (tag.prod (real.prod store)) (by rintro ⟨⟩ ⟨⟩; simp)

theorem expr {a : s.Target} : s.Fits (s.Expr a) := by
  let spell (k : Σ i : s.Key, s.Coef i.tag a) : s.Expr a := DFinsupp.single k.1 k.2
  apply surj (fun l => (l.map spell).sum) ((key.sigma fun _ => coef).list)
  intro x
  induction x using DFinsupp.induction with
  | h0 => exact ⟨[], rfl⟩
  | ha i b _ _ _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨⟨i, b⟩ :: l, by simp [spell]⟩

theorem claim : s.Fits s.Claim :=
  surj (fun p : Σ a : s.Target, s.Sensor a × ℝ × s.Expr a =>
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
    (target.sigma fun _ => sensor.prod (real.prod expr))
    fun c => ⟨⟨c.target, c.sensor, c.offset, c.expr⟩, rfl⟩

theorem message : s.Fits s.Message :=
  inj (fun x => (x.parents, x.guard, x.tie))
    (owner.finset.prod (claim.finset.prod
      (target.sigma fun _ => sensor.prod (expr.prod expr)).option))
    (by rintro ⟨⟩ ⟨⟩; simp)

end Fits

instance : Inhabited s.Owner :=
  ⟨⟨0, 0, 0, Sum.inl 0⟩⟩

def Owner.socket (o : s.Owner) : s.Socket :=
  let f : s.Store ↪ s.Fund := Classical.choice Fits.store
  ⟨fun x => ⟨o, f x⟩, fun _ _ h => f.injective (congrArg Store.localId h)⟩

@[simp] theorem Owner.socket_owner (o : s.Owner) (x : s.Store) :
    (o.socket x).owner = o := rfl

def messageCode (s : Alphabet) : s.Message ↪ s.Fund :=
  Classical.choice Fits.message

/-! Memory partitioning -/

theorem partition_exists (I : Type) [Finite I] [Nonempty I] :
    Nonempty (I × s.Store ≃ s.Store) := by
  rw [← Cardinal.eq, mk_prod, lift_id'.{0, 1}]
  apply Cardinal.mul_eq_right (aleph0_le_mk _)
  · refine le_trans ?_ (aleph0_le_mk _)
    simp
  · simp

def channel (s : Alphabet) (I : Type) (i : I) : s.Socket :=
  if h : Finite I then by
    letI := h; haveI : Nonempty I := ⟨i⟩
    let e : I × s.Store ≃ s.Store := Classical.choice (partition_exists I)
    exact ⟨fun x => e (i, x), fun _ _ he => congrArg Prod.snd (e.injective he)⟩
  else Embedding.refl _

variable {I : Type} [Finite I]

theorem channel_joint : Injective (Function.uncurry fun i : I => ⇑(s.channel I i)) := by
  rcases isEmpty_or_nonempty I with h | h
  · rintro ⟨i, _⟩; exact isEmptyElim i
  simp only [channel, dite_eq_left (inferInstance : Finite I)]
  exact (Classical.choice (partition_exists (s := s) I)).injective

theorem channel_surj [Nonempty I] (x : s.Store) : ∃ i y, s.channel I i y = x := by
  obtain ⟨⟨i, y⟩, e⟩ := (Classical.choice (partition_exists (s := s) I)).surjective x
  simp only [channel, dite_eq_left (inferInstance : Finite I)]
  exact ⟨i, y, e⟩

end Alphabet
end Conjectures.Bsd.OraclePlateProof.Engine

end E01SyntaxAndCapacity
-- ===== end Conjectures.Bsd.OraclePlateProof.E01SyntaxAndCapacity =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B01aScaleField =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean standalone pure-germ `Scale` and `Scale.R` (via `Ideal.Quotient` on
moderate hyperreals modulo negligible hyperreals) for `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{Scale,Residue}.lean
-/

noncomputable section B01aScaleField

namespace Conjectures.Bsd.OraclePlateProof.Bridge

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. Growth & Scale -/

abbrev Grow {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.Grow g x y

abbrev Much {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.Much g x y

abbrev AlmostLE {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostLE g x y

abbrev AlmostEq {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostEq g x y

theorem grow_refl {g x : Hy ℝ} : Grow g x x := ⟨0, by simp⟩

theorem grow_of_le {g x y : Hy ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Grow g x y :=
  ⟨0, by simp [abs_of_nonneg hx, abs_of_nonneg (hx.trans h), h]⟩

theorem grow_trans {g x y z : Hy ℝ} (h1 : Grow g x y) (h2 : Grow g y z) : Grow g x z := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨n + m, ?_⟩
  rw [pow_add, mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hm
    (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _))

theorem grow_add {g x y z : Hy ℝ} (h1 : Grow g x z) (h2 : Grow g y z) : Grow g (x + y) z := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  have hB1 : (1 : Hy ℝ) ≤ max 2 |g| := le_trans (by norm_num) (le_max_left _ _)
  have hB2 : (2 : Hy ℝ) ≤ max 2 |g| := le_max_left _ _
  refine ⟨max n m + 1, ?_⟩
  calc |x + y|
      ≤ |x| + |y| := abs_add_le x y
    _ ≤ max 2 |g| ^ max n m * |z| + max 2 |g| ^ max n m * |z| := by
        apply add_le_add
        · exact hn.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hB1 (le_max_left n m)) (abs_nonneg z))
        · exact hm.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hB1 (le_max_right n m)) (abs_nonneg z))
    _ = 2 * (max 2 |g| ^ max n m * |z|) := by ring
    _ ≤ max 2 |g| * (max 2 |g| ^ max n m * |z|) :=
        mul_le_mul_of_nonneg_right hB2 (mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg z))
    _ = max 2 |g| ^ (max n m + 1) * |z| := by rw [pow_succ']; ring

theorem grow_neg {g x y : Hy ℝ} (h : Grow g x y) : Grow g (-x) y := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, by simpa only [abs_neg] using hn⟩

theorem grow_mul {g x y z w : Hy ℝ} (h1 : Grow g x z) (h2 : Grow g y w) :
    Grow g (x * y) (z * w) := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨n + m, ?_⟩
  rw [abs_mul, abs_mul, pow_add]
  calc |x| * |y|
      ≤ (max 2 |g| ^ n * |z|) * (max 2 |g| ^ m * |w|) :=
        mul_le_mul hn hm (abs_nonneg y)
          (mul_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) (abs_nonneg z))
    _ = max 2 |g| ^ n * max 2 |g| ^ m * (|z| * |w|) := by ring

theorem grow_one_of_abs_le {g x : Hy ℝ} (h : |x| ≤ 1) : Grow g x 1 :=
  ⟨0, by simpa using h⟩

theorem grow_change_base {x y z : Hy ℝ} (h : Grow y x 1) (hz : Grow x z 1) : Grow y z 1 := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hz
  change |x| ≤ max 2 |y| ^ n * |1| at hn
  change |z| ≤ max 2 |x| ^ m * |1| at hm
  rw [abs_one, mul_one] at hn hm
  have hB1 : (1 : Hy ℝ) ≤ max 2 |y| := le_trans (by norm_num) (le_max_left _ _)
  have hB2 : (2 : Hy ℝ) ≤ max 2 |y| := le_max_left _ _
  have hmx : max 2 |x| ≤ max 2 |y| ^ (n + 1) := by
    apply max_le
    · exact hB2.trans (by
        have := pow_le_pow_right₀ hB1 (Nat.succ_le_succ (Nat.zero_le n))
        simpa [pow_one] using this)
    · exact hn.trans (pow_le_pow_right₀ hB1 (Nat.le_succ n))
  refine ⟨(n + 1) * m, ?_⟩
  change |z| ≤ max 2 |y| ^ ((n + 1) * m) * |1|
  rw [abs_one, mul_one, pow_mul]
  exact hm.trans (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmx m)

/-- Polynomial growth strictly below `PlaneExt.hHorizonH`. -/
def BelowHorizon (x : Hy ℝ) : Prop := Much x 1 PlaneExt.hHorizonH

/-- Verbatim polynomial growth scale strictly below the sparse horizon. -/
structure Scale where
  v : Hy ℝ
  two_le : (2 : Hy ℝ) ≤ v
  below : BelowHorizon v

namespace Scale

theorem v_pos (G : Scale) : 0 < G.v := lt_of_lt_of_le (by norm_num) G.two_le

def Mod (G : Scale) (x : Hy ℝ) : Prop := Grow G.v x 1

theorem mod_zero (G : Scale) : G.Mod 0 := grow_one_of_abs_le (by simp)
theorem mod_one (G : Scale) : G.Mod 1 := grow_one_of_abs_le (by simp)
theorem mod_add (G : Scale) {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) : G.Mod (x + y) :=
  grow_add hx hy
theorem mod_neg (G : Scale) {x : Hy ℝ} (hx : G.Mod x) : G.Mod (-x) := grow_neg hx
theorem mod_sub (G : Scale) {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) : G.Mod (x - y) := by
  rw [sub_eq_add_neg]; exact G.mod_add hx (G.mod_neg hy)
theorem mod_mul (G : Scale) {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) : G.Mod (x * y) := by
  change Grow G.v (x * y) 1
  rw [show (1 : Hy ℝ) = 1 * 1 by ring]
  exact grow_mul hx hy

theorem mod_pow (G : Scale) {x : Hy ℝ} (hx : G.Mod x) : ∀ n : ℕ, G.Mod (x ^ n)
  | 0 => by rw [pow_zero]; exact G.mod_one
  | n + 1 => by rw [pow_succ]; exact G.mod_mul (G.mod_pow hx n) hx

def Negligible (G : Scale) (x : Hy ℝ) : Prop := Much G.v x 1

theorem negligible_zero (G : Scale) : G.Negligible 0 := by
  rintro ⟨n, hn⟩
  change |1| ≤ max 2 |G.v| ^ n * |0| at hn
  simp only [abs_one, abs_zero, mul_zero] at hn
  linarith

theorem neg_mul_lt_one {G : Scale} {x : Hy ℝ} (hx : G.Negligible x) (k : ℕ) :
    max 2 |G.v| ^ k * |x| < 1 := by
  by_contra hge; push Not at hge
  exact hx ⟨k, by simpa only [abs_one] using hge⟩

theorem negligible_add {G : Scale} {x y : Hy ℝ} (hx : G.Negligible x) (hy : G.Negligible y) :
    G.Negligible (x + y) := by
  rintro ⟨n, hn⟩
  change |1| ≤ max 2 |G.v| ^ n * |x + y| at hn
  rw [abs_one] at hn
  have hB2 : (2 : Hy ℝ) ≤ max 2 |G.v| := le_max_left _ _
  have h1 := neg_mul_lt_one hx (n + 1)
  have h2 := neg_mul_lt_one hy (n + 1)
  have htri : |x + y| ≤ |x| + |y| := abs_add_le x y
  have hlow : (2 : Hy ℝ) ≤ max 2 |G.v| ^ (n + 1) * |x + y| := by
    calc (2 : Hy ℝ) = 2 * 1 := by ring
      _ ≤ max 2 |G.v| * (max 2 |G.v| ^ n * |x + y|) :=
          mul_le_mul hB2 hn zero_le_one (by linarith)
      _ = max 2 |G.v| ^ (n + 1) * |x + y| := by rw [pow_succ']; ring
  have hhi : max 2 |G.v| ^ (n + 1) * |x + y| ≤
      max 2 |G.v| ^ (n + 1) * |x| + max 2 |G.v| ^ (n + 1) * |y| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left htri (pow_nonneg (by linarith) _)
  linarith

theorem negligible_neg {G : Scale} {x : Hy ℝ} (hx : G.Negligible x) : G.Negligible (-x) :=
  fun ⟨n, hn⟩ => hx ⟨n, by simpa only [abs_neg] using hn⟩

theorem negligible_mul_mod {G : Scale} {x y : Hy ℝ} (hx : G.Negligible x) (hy : G.Mod y) :
    G.Negligible (x * y) := by
  rintro ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hy
  change |1| ≤ max 2 |G.v| ^ n * |x * y| at hn
  change |y| ≤ max 2 |G.v| ^ m * |1| at hm
  rw [abs_one] at hn; rw [abs_one, mul_one] at hm
  have hB : 0 ≤ max 2 |G.v| := le_trans (by norm_num) (le_max_left _ _)
  have hlt := neg_mul_lt_one hx (n + m)
  have hle : max 2 |G.v| ^ n * |x * y| ≤ max 2 |G.v| ^ (n + m) * |x| := by
    rw [abs_mul, pow_add]
    calc max 2 |G.v| ^ n * (|x| * |y|)
        ≤ max 2 |G.v| ^ n * (|x| * max 2 |G.v| ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (abs_nonneg x)) (pow_nonneg hB _)
      _ = max 2 |G.v| ^ n * max 2 |G.v| ^ m * |x| := by ring
  linarith

theorem negligible_abs {G : Scale} {x : Hy ℝ} (hx : G.Negligible x) : G.Negligible |x| :=
  fun ⟨n, hn⟩ => hx ⟨n, by simpa only [abs_abs] using hn⟩

theorem negligible_of_abs_le {G : Scale} {x y : Hy ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : G.Negligible y) : G.Negligible x := by
  rintro ⟨n, hn⟩
  exact hy ⟨n, hn.trans (mul_le_mul_of_nonneg_left
    (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)
    (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _))⟩

theorem mod_inv_of_not_neg {G : Scale} {x : Hy ℝ} (hx : ¬ G.Negligible x) : G.Mod x⁻¹ := by
  obtain ⟨n, hn⟩ := not_not.mp hx
  change |1| ≤ max 2 |G.v| ^ n * |x| at hn
  rw [abs_one] at hn
  have hpos : 0 < |x| := by
    by_contra h0; push Not at h0
    have hz : |x| = 0 := le_antisymm h0 (abs_nonneg x)
    rw [hz, mul_zero] at hn; linarith
  exact ⟨n, by rw [abs_inv, abs_one, mul_one, inv_le_iff_one_le_mul₀ hpos]; exact hn⟩

instance : Preorder Scale where
  le D G := G.Mod D.v
  le_refl G := ⟨1, by simp [abs_of_pos G.v_pos]⟩
  le_trans _ _ _ h1 h2 := grow_change_base h2 h1

theorem mod_mono {D G : Scale} (h : D ≤ G) {x : Hy ℝ} (hx : D.Mod x) : G.Mod x :=
  grow_change_base h hx

theorem negligible_mono {D G : Scale} (h : D ≤ G) {x : Hy ℝ} (hx : G.Negligible x) :
    D.Negligible x := by
  rintro ⟨m, hm⟩
  obtain ⟨n, hn⟩ := h
  change |D.v| ≤ max 2 |G.v| ^ n * |1| at hn
  change |1| ≤ max 2 |D.v| ^ m * |x| at hm
  rw [abs_one, mul_one] at hn
  have hB1 : (1 : Hy ℝ) ≤ max 2 |G.v| := le_trans (by norm_num) (le_max_left _ _)
  have hB2 : (2 : Hy ℝ) ≤ max 2 |G.v| := le_max_left _ _
  have hmx : max 2 |D.v| ≤ max 2 |G.v| ^ (n + 1) :=
    max_le (hB2.trans (by
      have := pow_le_pow_right₀ hB1 (Nat.succ_le_succ (Nat.zero_le n))
      simpa [pow_one] using this)) (hn.trans (pow_le_pow_right₀ hB1 (Nat.le_succ n)))
  refine hx ⟨(n + 1) * m, hm.trans ?_⟩
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmx m) (abs_nonneg x)

/-- Subring of `G`-moderate hyperreals. -/
def modSubring (G : Scale) : Subring (Hy ℝ) :=
  ⟨⟨⟨⟨{x | G.Mod x}, fun hx hy => G.mod_mul hx hy⟩, G.mod_one⟩,
    fun hx hy => G.mod_add hx hy, G.mod_zero⟩,
    fun hx => G.mod_neg hx⟩

/-- Maximal ideal of `G`-negligible hyperreals inside `G.modSubring`. -/
def negIdeal (G : Scale) : Ideal G.modSubring :=
  ⟨⟨⟨{x | G.Negligible x.1}, fun hx hy => negligible_add hx hy⟩, G.negligible_zero⟩,
    fun c _ hx => by
      have h := negligible_mul_mod hx c.2
      rwa [mul_comm] at h⟩

instance negIdeal_isMaximal (G : Scale) : G.negIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => h1 ⟨0, by simp⟩, fun J x _ hx_not hxJ => ?_⟩
  have hnn : ¬ G.Negligible x.1 := hx_not
  have hx0 : x.1 ≠ 0 := fun h0 => hnn (h0 ▸ G.negligible_zero)
  let xi : G.modSubring := ⟨x.1⁻¹, mod_inv_of_not_neg hnn⟩
  have hmul : xi * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
  rw [← hmul]
  exact J.mul_mem_left xi hxJ

/-- The ordered residue field `G.R = modSubring / negIdeal`. -/
abbrev R (G : Scale) : Type := G.modSubring ⧸ G.negIdeal

instance instFieldR (G : Scale) : Field G.R := Ideal.Quotient.field G.negIdeal

def mkR (G : Scale) (x : Hy ℝ) (hx : G.Mod x) : G.R :=
  Ideal.Quotient.mk G.negIdeal ⟨x, hx⟩

def res (G : Scale) (x : Hy ℝ) : G.R :=
  if h : G.Mod x then G.mkR x h else 0

theorem mkR_eq_iff {G : Scale} {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) :
    G.mkR x hx = G.mkR y hy ↔ G.Negligible (x - y) := by
  rw [mkR, mkR, Ideal.Quotient.eq]
  rfl

private theorem almostLE_congr {G : Scale} {a1 b1 a2 b2 : Hy ℝ}
    (ha : G.Negligible (a1 - a2)) (hb : G.Negligible (b1 - b2)) :
    AlmostLE G.v a1 b1 ↔ AlmostLE G.v a2 b2 := by
  have step : ∀ {x1 y1 x2 y2 : Hy ℝ},
      G.Negligible (x1 - x2) → G.Negligible (y1 - y2) →
      AlmostLE G.v x1 y1 → AlmostLE G.v x2 y2 := by
    intro x1 y1 x2 y2 h1 h2 hxy
    have he : max (x2 - y2) 0 ≤ max (x1 - y1) 0 + (|x1 - x2| + |y1 - y2|) :=
      max_le (by linarith [le_max_left (x1 - y1) 0, neg_abs_le (x1 - x2), le_abs_self (y1 - y2)])
        (by linarith [le_max_right (x1 - y1) 0, abs_nonneg (x1 - x2), abs_nonneg (y1 - y2)])
    exact negligible_of_abs_le (le_max_right _ _) he
      (negligible_add hxy (negligible_add (negligible_abs h1) (negligible_abs h2)))
  exact ⟨step ha hb, step (by simpa only [show a2 - a1 = -(a1 - a2) by ring] using negligible_neg ha)
    (by simpa only [show b2 - b1 = -(b1 - b2) by ring] using negligible_neg hb)⟩

instance instLinearOrderR (G : Scale) : LinearOrder G.R where
  le := Quotient.lift₂ (fun a b : G.modSubring => AlmostLE G.v a.1 b.1)
    (fun a1 b1 a2 b2 ha hb => propext (almostLE_congr
      (show G.Negligible (a1.1 - a2.1) from (Submodule.quotientRel_def G.negIdeal).mp ha)
      (show G.Negligible (b1.1 - b2.1) from (Submodule.quotientRel_def G.negIdeal).mp hb)))
  le_refl a := Quotient.inductionOn a fun x => by
    change G.Negligible (max (x.1 - x.1) 0); simp [G.negligible_zero]
  le_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 =>
    negligible_of_abs_le (le_max_right _ _)
      (max_le (by linarith [le_max_left (x.1 - y.1) 0, le_max_left (y.1 - z.1) 0])
        (by linarith [le_max_right (x.1 - y.1) 0, le_max_right (y.1 - z.1) 0]))
      (negligible_add h1 h2)
  le_antisymm a b := Quotient.inductionOn₂ a b fun x y h1 h2 =>
    (mkR_eq_iff x.2 y.2).mpr (by
      rcases le_or_gt 0 (x.1 - y.1) with hp | hn
      · change G.Negligible (max (x.1 - y.1) 0) at h1
        rwa [max_eq_left hp] at h1
      · change G.Negligible (max (y.1 - x.1) 0) at h2
        rw [max_eq_left (by linarith)] at h2
        simpa only [show x.1 - y.1 = -(y.1 - x.1) by ring] using negligible_neg h2)
  le_total a b := Quotient.inductionOn₂ a b fun x y => by
    rcases le_or_gt x.1 y.1 with h | h
    · exact Or.inl (by
        change G.Negligible (max (x.1 - y.1) 0)
        rw [max_eq_right (by linarith)]; exact G.negligible_zero)
    · exact Or.inr (by
        change G.Negligible (max (y.1 - x.1) 0)
        rw [max_eq_right (by linarith)]; exact G.negligible_zero)
  toDecidableLE := Classical.decRel _

/-- Hyperfinite cardinality bound at scale `G`. -/
class Small (G : Scale) (I : Obj.{0}) : Prop where
  finite : IsHFinite I
  card : G.Mod (hnatToReal (hcard I))

theorem Small.mono {D G : Scale} (h : D ≤ G) {I : Obj.{0}} (hs : D.Small I) : G.Small I :=
  ⟨hs.finite, mod_mono h hs.card⟩

end Scale
end Conjectures.Bsd.OraclePlateProof.Bridge

end B01aScaleField
-- ===== end Conjectures.Bsd.OraclePlateProof.B01aScaleField =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B01bLawCore =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim pure-germ `NSA.{Internal,Law,Legal,Solo,Present}` core for standalone
`PlateBuild.build` (zero weakened structs, zero custom tactics, zero p283/tainted imports).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{Internal,Horizon,Law,Legal,Solo,Present}.lean
-/

noncomputable section B01bLawCore

namespace Conjectures.Bsd.OraclePlateProof.Bridge

universe u v w

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.PlaneExt
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. Internal arrow primitives (`icomp`, `iid`, `iconst`) -/

theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G GermKit.D.{0})
    (hd : GermKit.tok d = I.token) : payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem first_le_stage (j : ShelfModel.Stage) : ShelfModel.Stage.first ≤ j :=
  ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
    Filter.Eventually.of_forall fun w => by
      change ShelfModel.Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
        ShelfModel.Sample.mk (Plane.trim Plane.Stage.first w.head) 0
      rw [Plane.trim_trim (Nat.zero_le _)]⟩

theorem fixed_token (α : Type) (j : ShelfModel.Stage) :
    (fixed α).token = GermKit.g j (fun _ => α) := by
  change GermKit.g ShelfModel.Stage.first (fun _ => α) = GermKit.g j (fun _ => α)
  exact (GermKit.g_reidx (Reidx.grow (first_le_stage j)) (fun _ => α)).symm

theorem germ_eq_of_pay_fixed {α : Type} {x : fixed α} {j : ShelfModel.Stage}
    {xv : ShelfModel.Sample → α} (hx : payload x = GermKit.pay j xv) :
    (x : Hy α) = germ j xv := by
  apply (germEquiv α).injective
  rw [show germEquiv α (germ j xv) = GermKit.g j xv from (germEquiv α).apply_symm_apply _]
  apply (GermKit.payCEquiv α).injective
  exact Subtype.ext hx

theorem pay_of_germ_fixed {α : Type} (x : fixed α) {j : ShelfModel.Stage}
    {xv : ShelfModel.Sample → α} (hx : (x : Hy α) = germ j xv) :
    payload x = GermKit.pay j xv := by
  change (GermKit.payCEquiv α (germEquiv α x)).1 = GermKit.pay j xv
  rw [hx, show germEquiv α (germ j xv) = GermKit.g j xv from (germEquiv α).apply_symm_apply _]
  rfl

def IsInternal {A B : Obj.{0}} (f : A → B) : Prop :=
  ∃ g : Arr A B, f = g

def icomp {A B C : Obj.{0}} (g : Arr B C) (f : Arr A B) : Arr A C := by
  let s1 := obj_pair_tok A B
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  let β := s1.choose_spec.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec.choose_spec.1
  have hB1 : B.token = GermKit.g j1 β := s1.choose_spec.choose_spec.choose_spec.2
  let s2 := obj_single_tok C
  let j2 := s2.choose
  let γ := s2.choose_spec.choose
  have hC2 : C.token = GermKit.g j2 γ := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r1 k)) := hB1.trans (GermKit.g_reidx r1 β).symm
  have hC : C.token = GermKit.g j (fun k => γ (r2 k)) := hC2.trans (GermKit.g_reidx r2 γ).symm
  have hF : (Arr A B).token = GermKit.g j (fun k => α (r1 k) → β (r1 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  have hG : (Arr B C).token = GermKit.g j (fun k => β (r1 k) → γ (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hB, hC]; rfl
  have hAC : (Arr A C).token = GermKit.g j (fun k => α (r1 k) → γ (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hC]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let pg := GermKit.exists_pay ((tok_payload g).trans (hG.trans (GermKit.g_reidx rf _).symm))
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  let d := GermKit.pay rg.stage (fun k => (gv k) ∘ (fv (rg k)))
  have hd : GermKit.tok d = (Arr A C).token :=
    (GermKit.tok_pay rg.stage _).trans (by
      change GermKit.g rg.stage (fun k => α (r1 (rf (rg k))) → γ (r2 (rf (rg k)))) = (Arr A C).token
      rw [GermKit.g_reidx rg (fun k => α (r1 (rf k)) → γ (r2 (rf k))),
          GermKit.g_reidx rf (fun k => α (r1 k) → γ (r2 k)), hAC])
  exact fromPayload (Arr A C) d hd

def iid (A : Obj.{0}) : Arr A A := by
  let s := obj_single_tok A
  let j := s.choose
  let α := s.choose_spec.choose
  have hA : A.token = GermKit.g j α := s.choose_spec.choose_spec
  have hAA : (Arr A A).token = GermKit.g j (fun k => α k → α k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA]; rfl
  exact fromPayload (Arr A A) (GermKit.pay j (fun k => fun x : α k => x))
    ((GermKit.tok_pay j _).trans hAA.symm)

def iconst (A : Obj.{0}) {B : Obj.{0}} (b : B) : Arr A B := by
  let s1 := obj_single_tok A
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec
  let s2 := obj_single_tok B
  let j2 := s2.choose
  let β := s2.choose_spec.choose
  have hB2 : B.token = GermKit.g j2 β := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r2 k)) := hB2.trans (GermKit.g_reidx r2 β).symm
  have hAB : (Arr A B).token = GermKit.g j (fun k => α (r1 k) → β (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  let pb := GermKit.exists_pay ((tok_payload b).trans hB)
  let rb := pb.choose
  let bv := pb.choose_spec.choose
  let d := GermKit.pay rb.stage (fun k => fun _ : α (r1 (rb k)) => bv k)
  have hd : GermKit.tok d = (Arr A B).token :=
    (GermKit.tok_pay rb.stage _).trans (by
      change GermKit.g rb.stage (fun k => α (r1 (rb k)) → β (r2 (rb k))) = (Arr A B).token
      rw [GermKit.g_reidx rb (fun k => α (r1 k) → β (r2 k)), hAB])
  exact fromPayload (Arr A B) d hd

theorem ieval_spec {A B : Obj.{0}} (f : Arr A B) (x : A)
    {j : ShelfModel.Stage} {α β : ShelfModel.Sample → Type}
    (hA : A.token = GermKit.g j α) (hB : B.token = GermKit.g j β)
    {rf : Reidx j} {fv : ∀ k, α (rf k) → β (rf k)}
    (hf : payload f = GermKit.pay rf.stage fv)
    {rx : Reidx rf.stage} {xv : ∀ k, α (rf (rx k))}
    (hx : payload x = GermKit.pay rx.stage xv) :
    payload (ieval f x) = GermKit.pay rx.stage (fun k => fv (rx k) (xv k)) := by
  dsimp only [ieval]
  rw [payload_fromPayload]
  let pt := obj_pair_tok A B
  let j0 := pt.choose
  let α0 := pt.choose_spec.choose
  let β0 := pt.choose_spec.choose_spec.choose
  have hA0 : A.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hB0 : B.token = GermKit.g j0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hF0 : (Arr A B).token = GermKit.g j0 (fun i => α0 i → β0 i) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA0, hB0]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF0)
  let rf0 := pf.choose
  let fv0 := pf.choose_spec.choose
  have hf0 : GermKit.pay rf0.stage fv0 = payload f := pf.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans (hA0.trans (GermKit.g_reidx rf0 α0).symm))
  let rx0 := px.choose
  let xv0 := px.choose_spec.choose
  have hx0 : GermKit.pay rx0.stage xv0 = payload x := px.choose_spec.choose_spec
  let m := rx0.stage.joint rx.stage
  let q0 : Reidx rx0.stage := Reidx.grow (ShelfModel.Stage.le_joint_left rx0.stage rx.stage)
  let q : Reidx rx.stage := Reidx.grow (ShelfModel.Stage.le_joint_right rx0.stage rx.stage)
  have hα_eq : (fun k => α0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun k => α (rf (rx (q k)))) := by
    have ht : GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k)))) = GermKit.g m (fun k => α (rf (rx (q k)))) := by
      calc GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => α0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => α0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => α0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => α0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => α0 (rf0 k))
        _ = GermKit.g j0 α0 := GermKit.g_reidx rf0 α0
        _ = A.token := hA0.symm
        _ = GermKit.g j α := hA
        _ = GermKit.g rf.stage (fun k => α (rf k)) := (GermKit.g_reidx rf α).symm
        _ = GermKit.g rx.stage (fun k => α (rf (rx k))) :=
            (GermKit.g_reidx rx (fun k => α (rf k))).symm
        _ = GermKit.g q.stage (fun k => α (rf (rx (q k)))) :=
            (GermKit.g_reidx q (fun k => α (rf (rx k)))).symm
        _ = GermKit.g m (fun k => α (rf (rx (q k)))) := rfl
    exact GermKit.geq.mp ht
  have hβ_eq : (fun k => β0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun k => β (rf (rx (q k)))) := by
    have ht : GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k)))) = GermKit.g m (fun k => β (rf (rx (q k)))) := by
      calc GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => β0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => β0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => β0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => β0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => β0 (rf0 k))
        _ = GermKit.g j0 β0 := GermKit.g_reidx rf0 β0
        _ = B.token := hB0.symm
        _ = GermKit.g j β := hB
        _ = GermKit.g rf.stage (fun k => β (rf k)) := (GermKit.g_reidx rf β).symm
        _ = GermKit.g rx.stage (fun k => β (rf (rx k))) :=
            (GermKit.g_reidx rx (fun k => β (rf k))).symm
        _ = GermKit.g q.stage (fun k => β (rf (rx (q k)))) :=
            (GermKit.g_reidx q (fun k => β (rf (rx k)))).symm
        _ = GermKit.g m (fun k => β (rf (rx (q k)))) := rfl
    exact GermKit.geq.mp ht
  have hf_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))) → β0 (rf0 (rx0 (q0 k))), fv0 (rx0 (q0 k))⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α (rf (rx (q k))) → β (rf (rx (q k))), fv (rx (q k))⟩) := by
    have ht : GermKit.pay m (fun k => fv0 (rx0 (q0 k))) = GermKit.pay m (fun k => fv (rx (q k))) := by
      calc GermKit.pay m (fun k => fv0 (rx0 (q0 k)))
          = GermKit.pay q0.stage (fun k => fv0 (rx0 (q0 k))) := rfl
        _ = GermKit.pay rx0.stage (fun k => fv0 (rx0 k)) :=
            GermKit.pay_reidx q0 (fun k => fv0 (rx0 k))
        _ = GermKit.pay rf0.stage fv0 := GermKit.pay_reidx rx0 fv0
        _ = payload f := hf0
        _ = GermKit.pay rf.stage fv := hf
        _ = GermKit.pay rx.stage (fun k => fv (rx k)) := (GermKit.pay_reidx rx fv).symm
        _ = GermKit.pay q.stage (fun k => fv (rx (q k))) :=
            (GermKit.pay_reidx q (fun k => fv (rx k))).symm
        _ = GermKit.pay m (fun k => fv (rx (q k))) := rfl
    exact GermKit.geq.mp ht
  have hx_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))), xv0 (q0 k)⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α (rf (rx (q k))), xv (q k)⟩) := by
    have ht : GermKit.pay m (fun k => xv0 (q0 k)) = GermKit.pay m (fun k => xv (q k)) := by
      calc GermKit.pay m (fun k => xv0 (q0 k))
          = GermKit.pay q0.stage (fun k => xv0 (q0 k)) := rfl
        _ = GermKit.pay rx0.stage xv0 := GermKit.pay_reidx q0 xv0
        _ = payload x := hx0
        _ = GermKit.pay rx.stage xv := hx
        _ = GermKit.pay q.stage (fun k => xv (q k)) := (GermKit.pay_reidx q xv).symm
        _ = GermKit.pay m (fun k => xv (q k)) := rfl
    exact GermKit.geq.mp ht
  change GermKit.pay rx0.stage (fun k => fv0 (rx0 k) (xv0 k)) = _
  rw [← GermKit.pay_reidx q0, ← GermKit.pay_reidx q]
  apply GermKit.geq.mpr
  refine ((hα_eq.and hβ_eq).and (hf_eq.and hx_eq)).mono fun k ⟨⟨hαk, hβk⟩, hfk, hxk⟩ => ?_
  have hd_app : ∀ {A1 B1 A2 B2 : Type} {f1 : A1 → B1} {f2 : A2 → B2} {a1 : A1} {a2 : A2},
      A1 = A2 → B1 = B2 →
      (⟨A1 → B1, f1⟩ : GermKit.D) = ⟨A2 → B2, f2⟩ →
      (⟨A1, a1⟩ : GermKit.D) = ⟨A2, a2⟩ →
      (⟨B1, f1 a1⟩ : GermKit.D) = ⟨B2, f2 a2⟩ := by
    rintro A1 B1 _ _ f1 f2 a1 a2 rfl rfl h1 h2
    rw [GermKit.dyn_inj h1, GermKit.dyn_inj h2]
  exact hd_app hαk hβk hfk hxk

theorem icomp_apply {A B C : Obj.{0}} (g : Arr B C) (f : Arr A B) (a : A) :
    ieval (icomp g f) a = ieval g (ieval f a) := by
  let s1 := obj_pair_tok A B
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  let β := s1.choose_spec.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec.choose_spec.1
  have hB1 : B.token = GermKit.g j1 β := s1.choose_spec.choose_spec.choose_spec.2
  let s2 := obj_single_tok C
  let j2 := s2.choose
  let γ := s2.choose_spec.choose
  have hC2 : C.token = GermKit.g j2 γ := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r1 k)) := hB1.trans (GermKit.g_reidx r1 β).symm
  have hC : C.token = GermKit.g j (fun k => γ (r2 k)) := hC2.trans (GermKit.g_reidx r2 γ).symm
  have hF : (Arr A B).token = GermKit.g j (fun k => α (r1 k) → β (r1 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  have hG : (Arr B C).token = GermKit.g j (fun k => β (r1 k) → γ (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hB, hC]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  have hf : payload f = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
  let pg := GermKit.exists_pay ((tok_payload g).trans (hG.trans (GermKit.g_reidx rf _).symm))
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  have hg : payload g = GermKit.pay rg.stage gv := pg.choose_spec.choose_spec.symm
  have hfg : payload (icomp g f) = GermKit.pay rg.stage (fun k => (gv k) ∘ (fv (rg k))) := by
    dsimp only [icomp]; exact payload_fromPayload _ _
  let pa := GermKit.exists_pay ((tok_payload a).trans
    (hA.trans (GermKit.g_reidx (rf.comp rg) _).symm))
  let ra := pa.choose
  let av := pa.choose_spec.choose
  have ha : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
  apply payload_inj
  have h1 := ieval_spec (icomp g f) a hA hC hfg (rx := ra) ha
  have h2 := ieval_spec f a hA hB hf (rx := rg.comp ra) ha
  have h3 := ieval_spec g (ieval f a)
    (hB.trans (GermKit.g_reidx rf _).symm)
    (hC.trans (GermKit.g_reidx rf _).symm)
    hg (rx := ra) h2
  exact h1.trans h3.symm

theorem iid_apply {A : Obj.{0}} (a : A) : ieval (iid A) a = a := by
  let s := obj_single_tok A
  let j := s.choose
  let α := s.choose_spec.choose
  have hA : A.token = GermKit.g j α := s.choose_spec.choose_spec
  have hid : payload (iid A) = GermKit.pay j (fun k => fun x : α k => x) := by
    dsimp only [iid]; exact payload_fromPayload _ _
  let r0 : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  let pa := GermKit.exists_pay ((tok_payload a).trans hA)
  let ra := pa.choose
  let av := pa.choose_spec.choose
  have ha : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
  apply payload_inj
  have h1 := ieval_spec (iid A) a hA hA (rf := r0) hid (rx := ra) ha
  exact h1.trans ha.symm

theorem iconst_apply {A B : Obj.{0}} (b : B) (a : A) : ieval (iconst A b) a = b := by
  let s1 := obj_single_tok A
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec
  let s2 := obj_single_tok B
  let j2 := s2.choose
  let β := s2.choose_spec.choose
  have hB2 : B.token = GermKit.g j2 β := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r2 k)) := hB2.trans (GermKit.g_reidx r2 β).symm
  let pb := GermKit.exists_pay ((tok_payload b).trans hB)
  let rb := pb.choose
  let bv := pb.choose_spec.choose
  have hb : payload b = GermKit.pay rb.stage bv := pb.choose_spec.choose_spec.symm
  have hcb : payload (iconst A b) = GermKit.pay rb.stage (fun k => fun _ : α (r1 (rb k)) => bv k) := by
    dsimp only [iconst]; exact payload_fromPayload _ _
  let pa := GermKit.exists_pay ((tok_payload a).trans (hA.trans (GermKit.g_reidx rb _).symm))
  let ra := pa.choose
  let av := pa.choose_spec.choose
  have ha : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
  apply payload_inj
  have h1 := ieval_spec (iconst A b) a hA hB (rf := rb) hcb (rx := ra) ha
  exact h1.trans ((GermKit.pay_reidx ra bv).trans hb.symm)

theorem truth_iff_eventually {j : ShelfModel.Stage} (fp : ShelfModel.Sample → Prop) :
    Truth (germ j fp) ↔ ∀ᶠ k in base j, fp k := by
  have he : germEquiv Prop (germ j fp) = GermKit.g j fp := (germEquiv Prop).apply_symm_apply _
  have h1 : Truth (germ j fp) ↔ GermKit.g j fp = GermKit.gc Prop True :=
    ⟨fun h => Subtype.ext (by rwa [← he]), fun h => by change (germEquiv Prop (germ j fp)).1 = _; rw [he, h]⟩
  have hconst : GermKit.gc Prop True = GermKit.g j (fun _ => True) := by
    have hgc : germEquiv Prop (std True) = GermKit.gc Prop True := rfl
    rw [← hgc, ← germ_const j True]
    exact (germEquiv Prop).apply_symm_apply _
  rw [h1, hconst]
  exact GermKit.geq.trans ⟨fun h => h.mono fun _ hk => Eq.mp hk.symm trivial,
    fun h => h.mono fun _ hk => propext ⟨fun _ => trivial, fun _ => hk⟩⟩

theorem not_truth_iff_eventually {j : ShelfModel.Stage} (fp : ShelfModel.Sample → Prop) :
    ¬ Truth (germ j fp) ↔ ∀ᶠ k in base j, ¬ fp k := by
  rw [truth_iff_eventually]
  exact ⟨fun hn => ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))).mp
      (Eventually.of_forall fun k => Classical.em (fp k))).resolve_left hn,
    fun hne hp => (Filter.Eventually.exists (hp.and hne)).elim fun _ ⟨h1, h2⟩ => h2 h1⟩

/-! ## 2. Verbatim `Testable`, `Probe`, `Space`, `Law`, `Plot`, `Legal`, `AllLegal` -/

def underN (δ b : Hy ℕ) (n : ℕ) : Prop := b ≤ δ ^ n

class Testable (A : Obj.{0}) : Prop where
  finite : IsHFinite A
  card : ∃ n : ℕ, underN hHorizonN (hcard A) n

structure Probe where
  obj : Obj.{0}
  test : Testable obj

instance : Coe Probe Obj.{0} := ⟨Probe.obj⟩
instance : CoeSort Probe Type := ⟨fun I => I.obj.El⟩

structure Space where
  Carrier : Type u
  plot {I : Probe} : (I → Carrier) → Prop
  empty {I : Probe} (h : ¬ Nonempty I) (x : I → Carrier) : plot x
  reindex {I J : Probe} {x : I → Carrier} (h : plot x)
    (r : Arr J.obj I.obj) : plot (fun j => x (ieval r j))
  patch {I : Probe} (p : IPred I.obj) {x y z : I → Carrier}
    (hx : plot x) (hy : plot y)
    (hl : ∀ i, Truth (ieval p i) → z i = x i)
    (hr : ∀ i, ¬ Truth (ieval p i) → z i = y i) : plot z

instance : CoeSort Space.{u} (Type u) := ⟨Space.Carrier⟩

class Law (α : Sort u) (S : outParam Space.{v}) where
  code : α → S

def Plot {I : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop := S.plot (fun i => Law.code (x i))

def Legal {α : Sort u} {S : Space.{v}} [Law α S] (x : α) : Prop :=
  ∀ (I : Probe), Plot (fun _ : I => x)

class AllLegal (α : Sort u) {S : Space.{v}} [Law α S] : Prop where
  legal_all : ∀ x : α, Legal x

export AllLegal (legal_all)

theorem Legal.plot {α : Sort u} {S : Space.{v}} [Law α S] {x : α} (h : Legal x)
    {I : Probe} : Plot (fun _ : I => x) := h I

theorem Plot.reindex {I J : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (hx : Plot x) (r : Arr J.obj I.obj) :
    Plot (fun j => x (ieval r j)) := S.reindex hx r

theorem Plot.legal {I : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (hx : Plot x) (i : I) : Legal (x i) := by
  intro J
  have h := S.reindex hx (iconst J.obj i)
  have eq : (fun j : J => Law.code (x (ieval (iconst J.obj i) j))) =
      fun _ => Law.code (x i) :=
    funext fun j => congrArg (fun k => Law.code (x k)) (iconst_apply i j)
  exact (congrArg S.plot eq).mp h

def Space.locality (S : Space.{u}) {I : Probe} (p : IPred I.obj) {x : I → S}
    (yes : ∀ r : Arr I.obj I.obj, (∀ i, Truth (ieval r i |> ieval p)) → S.plot (fun i => x (ieval r i)))
    (no : ∀ r : Arr I.obj I.obj, (∀ i, ¬ Truth (ieval r i |> ieval p)) → S.plot (fun i => x (ieval r i))) :
    S.plot x := by
  by_cases h : ∀ i, Truth (ieval p i)
  · simpa only [iid_apply] using yes (iid I.obj) (fun i => by rw [iid_apply]; exact h i)
  by_cases g : ∀ i, ¬ Truth (ieval p i)
  · simpa only [iid_apply] using no (iid I.obj) (fun i => by rw [iid_apply]; exact g i)
  push Not at h g
  obtain ⟨j_no, hj_no⟩ := h
  obtain ⟨j_yes, hj_yes⟩ := g
  -- Build internal branch selectors `ry` and `rn` directly at a common germ stage
  obtain ⟨j0, α, hI⟩ := obj_single_tok I.obj
  have hP0 : (IPred I.obj).token = GermKit.g j0 (fun k => α k → Prop) := by
    change (Arr I.obj (fixed Prop)).token = _; rw [Arr, obj₂, Obj.token_ofToken, hI]; rfl
  let pp := GermKit.exists_pay ((tok_payload p).trans hP0)
  let rp := pp.choose; let pv := pp.choose_spec.choose
  have hp : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
  let py := GermKit.exists_pay ((tok_payload j_yes).trans (hI.trans (GermKit.g_reidx rp α).symm))
  let ry0 := py.choose; let yv := py.choose_spec.choose
  have hy_pay : payload j_yes = GermKit.pay ry0.stage yv := py.choose_spec.choose_spec.symm
  let pn := GermKit.exists_pay ((tok_payload j_no).trans (hI.trans (GermKit.g_reidx rp α).symm))
  let rn0 := pn.choose; let nv := pn.choose_spec.choose
  have hn_pay : payload j_no = GermKit.pay rn0.stage nv := pn.choose_spec.choose_spec.symm
  let m := ry0.stage.joint rn0.stage
  let qy : Reidx ry0.stage := Reidx.grow (ShelfModel.Stage.le_joint_left ry0.stage rn0.stage)
  let qn : Reidx rn0.stage := Reidx.grow (ShelfModel.Stage.le_joint_right ry0.stage rn0.stage)
  let cy : Reidx rp.stage := ry0.comp qy
  let cn : Reidx rp.stage := rn0.comp qn
  let αm : ShelfModel.Sample → Type := fun k => α (rp (cy k))
  have hAm : I.obj.token = GermKit.g m αm := by
    calc I.obj.token = GermKit.g j0 α := hI
      _ = GermKit.g rp.stage (fun k => α (rp k)) := (GermKit.g_reidx rp α).symm
      _ = GermKit.g m αm := (GermKit.g_reidx cy (fun k => α (rp k))).symm
  have hII : (Arr I.obj I.obj).token = GermKit.g m (fun k => αm k → αm k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hAm]; rfl
  let pvm : ∀ k, αm k → Prop := fun k => pv (cy k)
  let yvm : ∀ k, αm k := fun k => yv (qy k)
  have hpm : payload p = GermKit.pay m pvm :=
    hp.trans (GermKit.pay_reidx cy pv).symm
  have hym : payload j_yes = GermKit.pay m yvm :=
    hy_pay.trans (GermKit.pay_reidx qy yv).symm
  have h_yes_ev : ∀ᶠ k in base m, pvm k (yvm k) := by
    have he := ieval_spec p j_yes (hI.trans (GermKit.g_reidx rp α).symm) (fixed_token Prop rp.stage)
      (rf := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hp (rx := cy) hym
    have htr : Truth (ieval p j_yes) := hj_yes
    rw [germ_eq_of_pay_fixed he] at htr
    exact (truth_iff_eventually _).mp htr
  let r_yes_fn : ∀ k, αm k → αm k := fun k a => if pvm k a then a else yvm k
  let r_yes : Arr I.obj I.obj := fromPayload _ (GermKit.pay m r_yes_fn)
    ((GermKit.tok_pay m _).trans hII.symm)
  have h_ry_in : ∀ i, Truth (ieval p (ieval r_yes i)) := by
    intro i
    let pi := GermKit.exists_pay ((tok_payload i).trans hAm)
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have h1 := ieval_spec r_yes i hAm hAm
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _) (rx := ri) hi
    have h2 := ieval_spec p (ieval r_yes i) hAm (fixed_token Prop m)
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpm (rx := ri) h1
    rw [germ_eq_of_pay_fixed h2, truth_iff_eventually]
    have hye : ∀ᶠ k in base ri.stage, pvm (ri k) (yvm (ri k)) := by
      change ∀ᶠ w in full, pvm (trim m w) (yvm (trim m w)) at h_yes_ev
      change ∀ᶠ w in full, pvm (ri (trim ri.stage w)) (yvm (ri (trim ri.stage w)))
      filter_upwards [h_yes_ev, ri.eqv] with w hw ew
      have ew' : ri (trim ri.stage w) = trim m w := ew
      rw [ew']; exact hw
    refine hye.mono fun k hk => ?_
    dsimp only [r_yes_fn]
    split
    · assumption
    · exact hk
  have h_ry_id : ∀ i, Truth (ieval p i) → ieval r_yes i = i := by
    intro i hpi
    let pi := GermKit.exists_pay ((tok_payload i).trans hAm)
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have h2 := ieval_spec p i hAm (fixed_token Prop m)
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpm (rx := ri) hi
    rw [germ_eq_of_pay_fixed h2, truth_iff_eventually] at hpi
    apply payload_inj
    rw [ieval_spec r_yes i hAm hAm
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _) (rx := ri) hi, hi]
    exact GermKit.pay_eq.mpr (hpi.mono fun k hk => by dsimp only [r_yes_fn]; rw [ite_eq_left hk])
  -- Build `r_no` symmetrically
  have h_α_eq : (fun k => α (rp (cn k))) =ᶠ[base m] αm := by
    have : GermKit.g m (fun k => α (rp (cn k))) = GermKit.g m αm := by
      change GermKit.g cn.stage (fun k => α (rp (cn k))) = GermKit.g cy.stage (fun k => α (rp (cy k)))
      rw [GermKit.g_reidx cn (fun k => α (rp k)), GermKit.g_reidx cy (fun k => α (rp k))]
    exact GermKit.geq.mp this
  let nvm : ∀ k, αm k := fun k =>
    if he : α (rp (cn k)) = αm k then cast he (nv (qn k)) else yvm k
  have hnm : payload j_no = GermKit.pay m nvm := by
    rw [hn_pay, ← GermKit.pay_reidx qn nv]
    apply GermKit.geq.mpr
    refine h_α_eq.mono fun k hk => ?_
    dsimp only [nvm]; rw [dite_eq_left hk]
    exact (GermKit.D.mk.injEq ..).mpr ⟨hk, (cast_heq ..).symm⟩
  have h_no_ev : ∀ᶠ k in base m, ¬ pvm k (nvm k) := by
    have he := ieval_spec p j_no hAm (fixed_token Prop m)
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpm
      (rx := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hnm
    have htr : ¬ Truth (ieval p j_no) := hj_no
    rw [germ_eq_of_pay_fixed he] at htr
    exact (not_truth_iff_eventually _).mp htr
  let r_no_fn : ∀ k, αm k → αm k := fun k a => if pvm k a then nvm k else a
  let r_no : Arr I.obj I.obj := fromPayload _ (GermKit.pay m r_no_fn)
    ((GermKit.tok_pay m _).trans hII.symm)
  have h_rn_out : ∀ i, ¬ Truth (ieval p (ieval r_no i)) := by
    intro i
    let pi := GermKit.exists_pay ((tok_payload i).trans hAm)
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have h1 := ieval_spec r_no i hAm hAm
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _) (rx := ri) hi
    have h2 := ieval_spec p (ieval r_no i) hAm (fixed_token Prop m)
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpm (rx := ri) h1
    rw [germ_eq_of_pay_fixed h2, not_truth_iff_eventually]
    have hne : ∀ᶠ k in base ri.stage, ¬ pvm (ri k) (nvm (ri k)) := by
      change ∀ᶠ w in full, ¬ pvm (trim m w) (nvm (trim m w)) at h_no_ev
      change ∀ᶠ w in full, ¬ pvm (ri (trim ri.stage w)) (nvm (ri (trim ri.stage w)))
      filter_upwards [h_no_ev, ri.eqv] with w hw ew
      have ew' : ri (trim ri.stage w) = trim m w := ew
      rw [ew']; exact hw
    refine hne.mono fun k hk => ?_
    dsimp only [r_no_fn]; split
    · exact hk
    · assumption
  have h_rn_id : ∀ i, ¬ Truth (ieval p i) → ieval r_no i = i := by
    intro i hpi
    let pi := GermKit.exists_pay ((tok_payload i).trans hAm)
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have h2 := ieval_spec p i hAm (fixed_token Prop m)
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hpm (rx := ri) hi
    rw [germ_eq_of_pay_fixed h2, not_truth_iff_eventually] at hpi
    apply payload_inj
    rw [ieval_spec r_no i hAm hAm
      (rf := ⟨m, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _) (rx := ri) hi, hi]
    exact GermKit.pay_eq.mpr (hpi.mono fun k hk => by dsimp only [r_no_fn]; rw [ite_eq_right hk])
  exact S.patch p (yes r_yes h_ry_in) (no r_no h_rn_out)
    (fun i hi => congrArg x (h_ry_id i hi).symm)
    (fun i hi => congrArg x (h_rn_id i hi).symm)

def trivialSpace (α : Type u) : Space.{u} where
  Carrier := α
  plot _ := True
  empty _ _ := trivial
  reindex _ _ := trivial
  patch _ _ _ _ _ _ _ _ := trivial

def Law.trivial (α : Sort u) : Law α (trivialSpace Unit) := ⟨fun _ => ()⟩

instance (p : Prop) : Law p (trivialSpace Unit) := Law.trivial p
instance (p : Prop) : AllLegal p := ⟨fun _ _ => trivial⟩

def Law.pull {α : Sort u} {β : Sort v} {S : Space.{w}} [Law β S] (f : α → β) : Law α S :=
  ⟨fun x => Law.code (f x)⟩

def Space.prod (S : Space.{u}) (T : Space.{v}) : Space.{max u v} where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _, T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r, T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩

def Space.hom (S : Space.{u}) (T : Space.{v}) : Space.{max u v} where
  Carrier := S → T → Prop
  plot {I} f :=
    ∀ (J : Probe) (r : Arr J.obj I.obj) (x : J → S) (y : J → T),
      S.plot x → (∀ j, f (ieval r j) (x j) (y j)) → T.plot y
  empty h _ _ r _ _ _ _ := T.empty (fun ⟨j⟩ => h ⟨ieval r j⟩) _
  reindex h r J e x y hx hxy :=
    h J (icomp r e) x y hx (fun j => by rw [icomp_apply]; exact hxy j)
  patch := by
    intro I p f g h hf hg hl hr J r x y hx hxy
    apply T.locality (icomp p r)
    · intro e he
      refine hf J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : Truth (ieval p (ieval r (ieval e j))) := by
        simpa only [icomp_apply] using he j
      rw [icomp_apply, ← hl _ hy]
      exact hxy _
    · intro e he
      refine hg J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : ¬ Truth (ieval p (ieval r (ieval e j))) := by
        simpa only [icomp_apply] using he j
      rw [icomp_apply, ← hr _ hy]
      exact hxy _

def Space.witness (S : Space.{u}) : Space.{u} where
  Carrier := S → Prop
  plot {I} c := ∃ w : I → S, S.plot w ∧ ∀ i, c i (w i)
  empty h _ := ⟨fun i => (h ⟨i⟩).elim, S.empty h _, fun i => (h ⟨i⟩).elim⟩
  reindex h r := let ⟨_, hw, hc⟩ := h; ⟨_, S.reindex hw r, fun _ => hc _⟩
  patch := by
    rintro I p x y z ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩ hl hr
    refine ⟨fun i => if Truth (ieval p i) then a i else b i,
      S.patch p ha hb (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), fun i => ?_⟩
    by_cases h : Truth (ieval p i)
    · dsimp only; rw [ite_eq_left h, hl _ h]; exact hxa _
    · dsimp only; rw [ite_eq_right h, hr _ h]; exact hyb _

def Law.present {α : Sort u} {β : Sort v} {S : Space.{w}} [Law α S] (R : α → β → Prop) :
    Law β S.witness :=
  ⟨fun b w => ∃ a, Law.code a = w ∧ R a b⟩

def Solo : Obj.{0} := fixed Unit
def solo : Solo := std ()

def Probe.solo : Probe where
  obj := fixed PUnit
  test := ⟨by
    change (GermKit.G.map Finite (GermKit.gc Type PUnit)).1 = (GermKit.gc Prop True).1
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun _ => propext ⟨fun _ => trivial, fun _ => inferInstanceAs (Finite PUnit)⟩,
    ⟨0, by
      change hyPred₂ (· ≤ ·) (hcard (fixed PUnit)) (hHorizonN ^ 0)
      rw [pow_zero]
      change hyPred₂ (· ≤ ·) ((germEquiv ℕ).symm (GermKit.g ShelfModel.Stage.first (fun _ => Nat.card PUnit))) (std 1)
      rw [← germ_const ShelfModel.Stage.first 1]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun _ => by simp)⟩⟩

end Conjectures.Bsd.OraclePlateProof.Bridge

end B01bLawCore
-- ===== end Conjectures.Bsd.OraclePlateProof.B01bLawCore =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B02InternalTools =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim pure-germ `NSA.{InternalLaw,IPredTelescope}`, `HPerm`, and `Harp.UnionObj`
primitives for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{InternalLaw,IPredTelescope}.lean
- OAI/NumberTheory/RankCircuits/HPerm.lean
- OAI/NumberTheory/RankCircuits/Harp/Arity.lean
-/

noncomputable section B02InternalTools

namespace Conjectures.Bsd.OraclePlateProof.Bridge

universe u v w

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.PlaneExt
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. Internal arrow helpers & `internalSpace` (`NSA/InternalLaw.lean`) -/

theorem isInternal_arr {A B : Obj.{0}} (f : Arr A B) : IsInternal (fun i => ieval f i) := ⟨f, rfl⟩

theorem IsInternal.comp {A B C : Obj.{0}} {f : B → C} (hf : IsInternal f)
    {g : A → B} (hg : IsInternal g) : IsInternal (fun x => f (g x)) := by
  rcases hf with ⟨f, rfl⟩
  rcases hg with ⟨g, rfl⟩
  exact ⟨icomp f g, funext fun _ => (icomp_apply f g _).symm⟩

theorem isInternal_const (A : Obj.{0}) {B : Obj.{0}} (y : B) : IsInternal (fun _ : A => y) :=
  ⟨iconst A y, funext fun _ => (iconst_apply y _).symm⟩

theorem obj_empty_arr {A B : Obj.{0}} (h : ¬ Nonempty A) : Nonempty (Arr A B) := by
  obtain ⟨j1, α, hA⟩ := obj_single_tok A
  obtain ⟨j2, β, hB⟩ := obj_single_tok B
  let m := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  have hAm : A.token = GermKit.g m (fun k => α (r1 k)) := hA.trans (GermKit.g_reidx r1 α).symm
  have hBm : B.token = GermKit.g m (fun k => β (r2 k)) := hB.trans (GermKit.g_reidx r2 β).symm
  have hem : ∀ᶠ k in base m, IsEmpty (α (r1 k)) := by
    by_contra hne
    have hex : ∀ᶠ k in base m, Nonempty (α (r1 k)) :=
      ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim m))).mp
        (Eventually.of_forall fun k => by
          by_cases hk : Nonempty (α (r1 k))
          · exact Or.inl hk
          · exact Or.inr (not_nonempty_iff.mp hk))).resolve_right hne
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hex
    let x : ∀ k, α (r1 (rr k)) := fun k => (hrr k).some
    have hx : GermKit.tok (GermKit.pay rr.stage x) = A.token :=
      (GermKit.tok_pay rr.stage x).trans ((GermKit.g_reidx rr (fun k => α (r1 k))).trans hAm.symm)
    exact h ⟨fromPayload A (GermKit.pay rr.stage x) hx⟩
  let α' : ShelfModel.Sample → Type := fun k =>
    if IsEmpty (α (r1 k)) then α (r1 k) else PEmpty
  have hα'_eq : GermKit.g m α' = A.token := by
    rw [hAm]; exact GermKit.geq.mpr (hem.mono fun k hk => by dsimp only [α']; rw [ite_eq_left hk])
  have hAB : (Arr A B).token = GermKit.g m (fun k => α' k → β (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, ← hα'_eq, hBm]; rfl
  let f0 : ∀ k, α' k → β (r2 k) := fun k a => by
    dsimp only [α'] at a
    split at a
    · rename_i he; exact he.elim a
    · exact PEmpty.elim a
  exact ⟨fromPayload (Arr A B) (GermKit.pay m f0) ((GermKit.tok_pay m f0).trans hAB.symm)⟩

theorem arr_nonempty {A B : Obj.{0}} (f : A → B) : Nonempty (Arr A B) := by
  by_cases h : Nonempty A
  · exact ⟨iconst A (f h.some)⟩
  · exact obj_empty_arr h

/-- Internal object plot space (verbatim `NSA.internalSpace`). -/
def internalSpace (A : Obj.{0}) : Space.{0} where
  Carrier := A
  plot := IsInternal
  empty {I} h _ := by
    obtain ⟨f⟩ := obj_empty_arr (A := I.obj) (B := A) h
    exact ⟨f, funext fun i => (h ⟨i⟩).elim⟩
  reindex h r := h.comp (isInternal_arr r)
  patch := by
    rintro I p x y z ⟨f, rfl⟩ ⟨g, rfl⟩ hl hr
    obtain ⟨j0, α, hI⟩ := obj_single_tok I.obj
    obtain ⟨j1, β, hA⟩ := obj_single_tok A
    let j := j0.joint j1
    let r0 := Reidx.grow (ShelfModel.Stage.le_joint_left j0 j1)
    let r1 := Reidx.grow (ShelfModel.Stage.le_joint_right j0 j1)
    have hIj : I.obj.token = GermKit.g j (fun k => α (r0 k)) := hI.trans (GermKit.g_reidx r0 α).symm
    have hAj : A.token = GermKit.g j (fun k => β (r1 k)) := hA.trans (GermKit.g_reidx r1 β).symm
    have hP0 : (IPred I.obj).token = GermKit.g j (fun k => α (r0 k) → Prop) := by
      change (Arr I.obj (fixed Prop)).token = _
      rw [Arr, obj₂, Obj.token_ofToken, hIj, fixed_token Prop j]; rfl
    have hIA : (Arr I.obj A).token = GermKit.g j (fun k => α (r0 k) → β (r1 k)) := by
      rw [Arr, obj₂, Obj.token_ofToken, hIj, hAj]; rfl
    let pp := GermKit.exists_pay ((tok_payload p).trans hP0)
    let rp := pp.choose; let pv := pp.choose_spec.choose
    have hp : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
    let pf := GermKit.exists_pay ((tok_payload f).trans (hIA.trans (GermKit.g_reidx rp _).symm))
    let rf := pf.choose; let fv := pf.choose_spec.choose
    have hf : payload f = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
    let pg := GermKit.exists_pay ((tok_payload g).trans (hIA.trans (GermKit.g_reidx (rp.comp rf) _).symm))
    let rg := pg.choose; let gv := pg.choose_spec.choose
    have hg : payload g = GermKit.pay rg.stage gv := pg.choose_spec.choose_spec.symm
    let c : Reidx j := (rp.comp rf).comp rg
    let hv : ∀ k, α (r0 (c k)) → β (r1 (c k)) := fun k a =>
      if pv (rf (rg k)) a then fv (rg k) a else gv k a
    have htok : GermKit.tok (GermKit.pay rg.stage hv) = (Arr I.obj A).token :=
      (GermKit.tok_pay rg.stage hv).trans (by
        change GermKit.g c.stage (fun k => α (r0 (c k)) → β (r1 (c k))) = _
        rw [GermKit.g_reidx c (fun k => α (r0 k) → β (r1 k)), hIA])
    let h := fromPayload (Arr I.obj A) (GermKit.pay rg.stage hv) htok
    refine ⟨h, funext fun i => ?_⟩
    let pi := GermKit.exists_pay ((tok_payload i).trans (hIj.trans (GermKit.g_reidx c _).symm))
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have he_p := ieval_spec p i (hIj.trans (GermKit.g_reidx rp _).symm) (fixed_token Prop rp.stage)
      (rf := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hp
      (rx := (rf.comp rg).comp ri) hi
    have he_f := ieval_spec f i (hIj.trans (GermKit.g_reidx (rp.comp rf) _).symm)
      (hAj.trans (GermKit.g_reidx (rp.comp rf) _).symm)
      (rf := ⟨rf.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hf
      (rx := rg.comp ri) hi
    have he_g := ieval_spec g i (hIj.trans (GermKit.g_reidx c _).symm)
      (hAj.trans (GermKit.g_reidx c _).symm)
      (rf := ⟨rg.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hg
      (rx := ri) hi
    have he_h := ieval_spec h i (hIj.trans (GermKit.g_reidx c _).symm)
      (hAj.trans (GermKit.g_reidx c _).symm)
      (rf := ⟨rg.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _)
      (rx := ri) hi
    by_cases hpi : Truth (ieval p i)
    · rw [hl i hpi]
      apply payload_inj; rw [he_f, he_h]
      rw [germ_eq_of_pay_fixed he_p, truth_iff_eventually] at hpi
      exact GermKit.pay_eq.mpr (hpi.mono fun k hk => by dsimp only [hv]; exact (ite_eq_left hk).symm)
    · rw [hr i hpi]
      apply payload_inj; rw [he_g, he_h]
      rw [germ_eq_of_pay_fixed he_p, not_truth_iff_eventually] at hpi
      exact GermKit.pay_eq.mpr (hpi.mono fun k hk => by dsimp only [hv]; exact (ite_eq_right hk).symm)

theorem arr_ext {A B : Obj.{0}} {f g : Arr A B} (h : ∀ a, ieval f a = ieval g a) : f = g := by
  obtain ⟨j, α, β, hA, hB⟩ := obj_pair_tok A B
  have hAB : (Arr A B).token = GermKit.g j (fun k => α k → β k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hAB)
  let rf := pf.choose; let fv := pf.choose_spec.choose
  have hf : payload f = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
  let pg := GermKit.exists_pay ((tok_payload g).trans (hAB.trans (GermKit.g_reidx rf _).symm))
  let rg := pg.choose; let gv := pg.choose_spec.choose
  have hg : payload g = GermKit.pay rg.stage gv := pg.choose_spec.choose_spec.symm
  apply payload_inj
  rw [hf, hg, ← GermKit.pay_reidx rg fv]
  apply GermKit.pay_eq.mpr
  by_contra hne
  have hdiff : ∀ᶠ k in base rg.stage, ∃ a : α (rf (rg k)), fv (rg k) a ≠ gv k a :=
    ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rg.stage))).mp
      (Eventually.of_forall fun k => by
        by_cases hk : fv (rg k) = gv k
        · exact Or.inl hk
        · exact Or.inr (Function.ne_iff.mp hk))).resolve_left hne
  obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hdiff
  let xv : ∀ k, α (rf (rg (rr k))) := fun k => (hrr k).choose
  have hx_tok : GermKit.tok (GermKit.pay rr.stage xv) = A.token :=
    (GermKit.tok_pay rr.stage xv).trans (by
      change GermKit.g rr.stage (fun k => α (rf (rg (rr k)))) = _
      rw [GermKit.g_reidx rr (fun k => α (rf (rg k))),
          GermKit.g_reidx rg (fun k => α (rf k)),
          GermKit.g_reidx rf α, hA])
  let x : A := fromPayload A (GermKit.pay rr.stage xv) hx_tok
  have hx := payload_fromPayload (I := A) (GermKit.pay rr.stage xv) hx_tok
  have hfx := ieval_spec f x hA hB (rf := rf) hf (rx := rg.comp rr) hx
  have hgx := ieval_spec g x (hA.trans (GermKit.g_reidx rf _).symm)
    (hB.trans (GermKit.g_reidx rf _).symm)
    (rf := rg) hg (rx := rr) hx
  have heq : GermKit.pay rr.stage (fun k => fv (rg (rr k)) (xv k)) =
      GermKit.pay rr.stage (fun k => gv (rr k) (xv k)) :=
    hfx.symm.trans ((congrArg payload (h x)).trans hgx)
  exact (Filter.Eventually.exists (GermKit.pay_eq.mp heq)).elim fun k hk =>
    (hrr k).choose_spec hk

/-! ## 2. Universe-0 dynamic space (`Dyn`) & `Law A dynSpace` -/

/-- Dynamic germ value at universe 1 (representing elements of any `A : Obj.{0}`). -/
abbrev DynVal : Type 1 := GermKit.G GermKit.D.{0}

def ibox {A : Obj.{0}} (x : A) : DynVal := payload x

theorem ibox_inj {A : Obj.{0}} {x y : A} (h : ibox x = ibox y) : x = y := payload_inj h

/-- Plot space of internal families of dynamic values (matching `internalSpace Dyn.{0}`). -/
def dynSpace : Space.{1} where
  Carrier := DynVal
  plot {I} f :=
    ∃ (j : ShelfModel.Stage) (α : ShelfModel.Sample → Type)
      (fv : ∀ k, α k → GermKit.D.{0}),
      I.obj.token = GermKit.g j α ∧
      ∀ (i : I), ∃ (r : Reidx j) (iv : ∀ k, α (r k)),
        payload i = GermKit.pay r.stage iv ∧
        f i = GermKit.g r.stage (fun k => fv (r k) (iv k))
  empty {I} h _ := by
    obtain ⟨j, α, hI⟩ := obj_single_tok I.obj
    exact ⟨j, α, fun _ _ => ⟨PUnit, PUnit.unit⟩, hI, fun i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J f ⟨j, α, fv, hI, hf⟩ r
    obtain ⟨j1, β, hJ⟩ := obj_single_tok J.obj
    let m := j.joint j1
    let rI := Reidx.grow (ShelfModel.Stage.le_joint_left j j1)
    let rJ := Reidx.grow (ShelfModel.Stage.le_joint_right j j1)
    have hIm : I.obj.token = GermKit.g m (fun k => α (rI k)) := hI.trans (GermKit.g_reidx rI α).symm
    have hJm : J.obj.token = GermKit.g m (fun k => β (rJ k)) := hJ.trans (GermKit.g_reidx rJ β).symm
    have hJI : (Arr J.obj I.obj).token = GermKit.g m (fun k => β (rJ k) → α (rI k)) := by
      rw [Arr, obj₂, Obj.token_ofToken, hJm, hIm]; rfl
    let pr := GermKit.exists_pay ((tok_payload r).trans hJI)
    let rr := pr.choose; let rv := pr.choose_spec.choose
    have hr_pay : payload r = GermKit.pay rr.stage rv := pr.choose_spec.choose_spec.symm
    refine ⟨rr.stage, fun k => β (rJ (rr k)), fun k b => fv (rI (rr k)) (rv k b),
      hJm.trans (GermKit.g_reidx rr _).symm, fun a => ?_⟩
    let pa := GermKit.exists_pay ((tok_payload a).trans (hJm.trans (GermKit.g_reidx rr _).symm))
    let ra := pa.choose; let av := pa.choose_spec.choose
    have ha_pay : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
    refine ⟨ra, av, ha_pay, ?_⟩
    have hra := ieval_spec r a hJm hIm (rf := rr) hr_pay (rx := ra) ha_pay
    obtain ⟨rb, bv, hb_pay, hfb⟩ := hf (ieval r a)
    dsimp only; rw [hfb]
    let m2 := ra.stage.joint rb.stage
    let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left ra.stage rb.stage)
    let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right ra.stage rb.stage)
    have hp_eq : GermKit.pay m2 (fun k => rv (ra (q1 k)) (av (q1 k))) =
        GermKit.pay m2 (fun k => bv (q2 k)) := by
      have h1 : GermKit.pay m2 (fun k => rv (ra (q1 k)) (av (q1 k))) =
          GermKit.pay ra.stage (fun k => rv (ra k) (av k)) :=
        GermKit.pay_reidx q1 (fun k => rv (ra k) (av k))
      have h2 : GermKit.pay m2 (fun k => bv (q2 k)) = GermKit.pay rb.stage bv :=
        GermKit.pay_reidx q2 bv
      rw [h1, h2, ← hra, ← hb_pay]
    have hfv_eq : (fun k => fv (rI (rr (ra (q1 k)))) (rv (ra (q1 k)) (av (q1 k)))) =ᶠ[base m2]
        (fun k => fv (rb (q2 k)) (bv (q2 k))) := by
      have hreq : (fun k => rI (rr (ra (q1 k)))) =ᶠ[base m2] (fun k => rb (q2 k)) := by
        change ∀ᶠ w in full, rI (rr (ra (q1 (trim m2 w)))) = rb (q2 (trim m2 w))
        filter_upwards [q1.eqv, ra.eqv, rr.eqv, rI.eqv, q2.eqv, rb.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ra.stage w from e1,
            show ra (trim ra.stage w) = trim rr.stage w from e2,
            show rr (trim rr.stage w) = trim m w from e3,
            show rI (trim m w) = trim j w from e4,
            show q2 (trim m2 w) = trim rb.stage w from e5,
            show rb (trim rb.stage w) = trim j w from e6]
      filter_upwards [hreq, GermKit.geq.mp hp_eq] with k hk hdk
      have hcast : ∀ {s1 s2 : ShelfModel.Sample} {x1 : α s1} {x2 : α s2},
          s1 = s2 → (⟨α s1, x1⟩ : GermKit.D.{0}) = ⟨α s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
        rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
      exact hcast hk hdk
    calc GermKit.g rb.stage (fun k => fv (rb k) (bv k))
        = GermKit.g m2 (fun k => fv (rb (q2 k)) (bv (q2 k))) := (GermKit.g_reidx q2 _).symm
      _ = GermKit.g m2 (fun k => fv (rI (rr (ra (q1 k)))) (rv (ra (q1 k)) (av (q1 k)))) :=
          GermKit.geq.mpr hfv_eq.symm
      _ = GermKit.g ra.stage (fun k => fv (rI (rr (ra k))) (rv (ra k) (av k))) :=
          GermKit.g_reidx q1 (fun k => fv (rI (rr (ra k))) (rv (ra k) (av k)))
  patch := by
    rintro I p x y z ⟨j1, α1, f1, hI1, hx⟩ ⟨j2, α2, f2, hI2, hy⟩ hl hr
    let j := j1.joint j2
    let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
    let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
    have hIj : I.obj.token = GermKit.g j (fun k => α1 (r1 k)) := hI1.trans (GermKit.g_reidx r1 α1).symm
    have hP0 : (IPred I.obj).token = GermKit.g j (fun k => α1 (r1 k) → Prop) := by
      change (Arr I.obj (fixed Prop)).token = _
      rw [Arr, obj₂, Obj.token_ofToken, hIj, fixed_token Prop j]; rfl
    let pp := GermKit.exists_pay ((tok_payload p).trans hP0)
    let rp := pp.choose; let pv := pp.choose_spec.choose
    have hp : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
    have hα_eq : (fun k => α1 (r1 (rp k))) =ᶠ[base rp.stage] (fun k => α2 (r2 (rp k))) := by
      have ht : GermKit.g rp.stage (fun k => α1 (r1 (rp k))) =
          GermKit.g rp.stage (fun k => α2 (r2 (rp k))) := by
        calc GermKit.g rp.stage (fun k => α1 (r1 (rp k)))
            = GermKit.g j (fun k => α1 (r1 k)) := GermKit.g_reidx rp (fun k => α1 (r1 k))
          _ = GermKit.g j1 α1 := GermKit.g_reidx r1 α1
          _ = I.obj.token := hI1.symm
          _ = GermKit.g j2 α2 := hI2
          _ = GermKit.g j (fun k => α2 (r2 k)) := (GermKit.g_reidx r2 α2).symm
          _ = GermKit.g rp.stage (fun k => α2 (r2 (rp k))) :=
              (GermKit.g_reidx rp (fun k => α2 (r2 k))).symm
      exact GermKit.geq.mp ht
    let fv : ∀ k, α1 (r1 (rp k)) → GermKit.D.{0} := fun k a =>
      if pv k a then f1 (r1 (rp k)) a
      else if he : α1 (r1 (rp k)) = α2 (r2 (rp k)) then f2 (r2 (rp k)) (cast he a)
      else f1 (r1 (rp k)) a
    refine ⟨rp.stage, fun k => α1 (r1 (rp k)), fv,
      hIj.trans (GermKit.g_reidx rp _).symm, fun i => ?_⟩
    let pi := GermKit.exists_pay ((tok_payload i).trans (hIj.trans (GermKit.g_reidx rp _).symm))
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    have he_p := ieval_spec p i (hIj.trans (GermKit.g_reidx rp _).symm) (fixed_token Prop rp.stage)
      (rf := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hp (rx := ri) hi
    refine ⟨ri, iv, hi, ?_⟩
    by_cases hpi : Truth (ieval p i)
    · rw [hl i hpi]
      rw [germ_eq_of_pay_fixed he_p, truth_iff_eventually] at hpi
      obtain ⟨r_x, ix, hix, hfx⟩ := hx i
      rw [hfx]
      let m2 := ri.stage.joint r_x.stage
      let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left ri.stage r_x.stage)
      let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right ri.stage r_x.stage)
      have hreq : (fun k => r1 (rp (ri (q1 k)))) =ᶠ[base m2] (fun k => r_x (q2 k)) := by
        change ∀ᶠ w in full, r1 (rp (ri (q1 (trim m2 w)))) = r_x (q2 (trim m2 w))
        filter_upwards [q1.eqv, ri.eqv, rp.eqv, r1.eqv, q2.eqv, r_x.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2,
            show rp (trim rp.stage w) = trim j w from e3,
            show r1 (trim j w) = trim j1 w from e4,
            show q2 (trim m2 w) = trim r_x.stage w from e5,
            show r_x (trim r_x.stage w) = trim j1 w from e6]
      have hdeq : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay m2 (fun k => ix (q2 k)) := by
        have h1 : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay ri.stage iv :=
          GermKit.pay_reidx q1 iv
        have h2 : GermKit.pay m2 (fun k => ix (q2 k)) = GermKit.pay r_x.stage ix :=
          GermKit.pay_reidx q2 ix
        rw [h1, h2, ← hi, ← hix]
      have hpi2 : ∀ᶠ k in base m2, pv (ri (q1 k)) (iv (q1 k)) := by
        change ∀ᶠ w in full, pv (ri (trim ri.stage w)) (iv (trim ri.stage w)) at hpi
        change ∀ᶠ w in full, pv (ri (q1 (trim m2 w))) (iv (q1 (trim m2 w)))
        filter_upwards [hpi, q1.eqv] with w hw ew
        rw [show q1 (trim m2 w) = trim ri.stage w from ew]; exact hw
      calc GermKit.g r_x.stage (fun k => f1 (r_x k) (ix k))
          = GermKit.g m2 (fun k => f1 (r_x (q2 k)) (ix (q2 k))) := (GermKit.g_reidx q2 _).symm
        _ = GermKit.g m2 (fun k => fv (ri (q1 k)) (iv (q1 k))) := by
            apply GermKit.geq.mpr
            filter_upwards [hreq, GermKit.geq.mp hdeq, hpi2] with k hk hdk hpik
            dsimp only [fv]; rw [ite_eq_left hpik]
            have hcast : ∀ {s1 s2 : ShelfModel.Sample} {x1 : α1 s1} {x2 : α1 s2},
                s1 = s2 → (⟨α1 s1, x1⟩ : GermKit.D.{0}) = ⟨α1 s2, x2⟩ → f1 s1 x1 = f1 s2 x2 := by
              rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
            exact hcast hk.symm hdk.symm
        _ = GermKit.g ri.stage (fun k => fv (ri k) (iv k)) :=
            GermKit.g_reidx q1 (fun k => fv (ri k) (iv k))
    · rw [hr i hpi]
      rw [germ_eq_of_pay_fixed he_p, not_truth_iff_eventually] at hpi
      obtain ⟨r_y, iy, hiy, hfy⟩ := hy i
      rw [hfy]
      let m2 := ri.stage.joint r_y.stage
      let q1 := Reidx.grow (ShelfModel.Stage.le_joint_left ri.stage r_y.stage)
      let q2 := Reidx.grow (ShelfModel.Stage.le_joint_right ri.stage r_y.stage)
      have hreq : (fun k => r2 (rp (ri (q1 k)))) =ᶠ[base m2] (fun k => r_y (q2 k)) := by
        change ∀ᶠ w in full, r2 (rp (ri (q1 (trim m2 w)))) = r_y (q2 (trim m2 w))
        filter_upwards [q1.eqv, ri.eqv, rp.eqv, r2.eqv, q2.eqv, r_y.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2,
            show rp (trim rp.stage w) = trim j w from e3,
            show r2 (trim j w) = trim j2 w from e4,
            show q2 (trim m2 w) = trim r_y.stage w from e5,
            show r_y (trim r_y.stage w) = trim j2 w from e6]
      have hdeq : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay m2 (fun k => iy (q2 k)) := by
        have h1 : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay ri.stage iv :=
          GermKit.pay_reidx q1 iv
        have h2 : GermKit.pay m2 (fun k => iy (q2 k)) = GermKit.pay r_y.stage iy :=
          GermKit.pay_reidx q2 iy
        rw [h1, h2, ← hi, ← hiy]
      have hpi2 : ∀ᶠ k in base m2, ¬ pv (ri (q1 k)) (iv (q1 k)) := by
        change ∀ᶠ w in full, ¬ pv (ri (trim ri.stage w)) (iv (trim ri.stage w)) at hpi
        change ∀ᶠ w in full, ¬ pv (ri (q1 (trim m2 w))) (iv (q1 (trim m2 w)))
        filter_upwards [hpi, q1.eqv] with w hw ew
        rw [show q1 (trim m2 w) = trim ri.stage w from ew]; exact hw
      have hα2 : ∀ᶠ k in base m2, α1 (r1 (rp (ri (q1 k)))) = α2 (r2 (rp (ri (q1 k)))) := by
        change ∀ᶠ w in full, α1 (r1 (rp (trim rp.stage w))) = α2 (r2 (rp (trim rp.stage w))) at hα_eq
        change ∀ᶠ w in full, α1 (r1 (rp (ri (q1 (trim m2 w))))) = α2 (r2 (rp (ri (q1 (trim m2 w)))))
        filter_upwards [hα_eq, q1.eqv, ri.eqv] with w hw e1 e2
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2]; exact hw
      calc GermKit.g r_y.stage (fun k => f2 (r_y k) (iy k))
          = GermKit.g m2 (fun k => f2 (r_y (q2 k)) (iy (q2 k))) := (GermKit.g_reidx q2 _).symm
        _ = GermKit.g m2 (fun k => fv (ri (q1 k)) (iv (q1 k))) := by
            apply GermKit.geq.mpr
            filter_upwards [hreq, GermKit.geq.mp hdeq, hpi2, hα2] with k hk hdk hpik hαk
            dsimp only [fv]; rw [ite_eq_right hpik, dite_eq_left hαk]
            have hcast : ∀ {s1 s2 : ShelfModel.Sample} {x1 : α2 s1} {x2 : α2 s2},
                s1 = s2 → (⟨α2 s1, x1⟩ : GermKit.D.{0}) = ⟨α2 s2, x2⟩ → f2 s1 x1 = f2 s2 x2 := by
              rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
            apply hcast hk.symm
            exact hdk.symm.trans ((GermKit.D.mk.injEq ..).mpr ⟨hαk, (cast_heq ..).symm⟩)
        _ = GermKit.g ri.stage (fun k => fv (ri k) (iv k)) :=
            GermKit.g_reidx q1 (fun k => fv (ri k) (iv k))

instance (A : Obj.{0}) : Law A dynSpace := ⟨ibox⟩

instance (A : Obj.{0}) : AllLegal A := ⟨fun x I => by
  obtain ⟨j, α, hI⟩ := obj_single_tok I.obj
  obtain ⟨jd, dv, hd⟩ := GermKit.g_surj _ (payload x)
  let m := j.joint jd
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j jd)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j jd)
  have hIm : I.obj.token = GermKit.g m (fun k => α (r1 k)) := hI.trans (GermKit.g_reidx r1 α).symm
  refine ⟨m, fun k => α (r1 k), fun k _ => dv (r2 k), hIm, fun i => ?_⟩
  let pi := GermKit.exists_pay ((tok_payload i).trans hIm)
  refine ⟨pi.choose, pi.choose_spec.choose, pi.choose_spec.choose_spec.symm, ?_⟩
  change payload x = GermKit.g pi.choose.stage (fun k => dv (r2 (pi.choose k)))
  rw [← hd]
  calc GermKit.g jd dv
      = GermKit.g m (fun k => dv (r2 k)) := (GermKit.g_reidx r2 dv).symm
    _ = GermKit.g pi.choose.stage (fun k => dv (r2 (pi.choose k))) :=
        (GermKit.g_reidx pi.choose (fun k => dv (r2 k))).symm⟩

/-! ## 3. `IPred` constants & `UnionObj` -/

def constIPred (I : Obj.{0}) (b : Prop) : IPred I := by
  let s := obj_single_tok I
  let j := s.choose; let α := s.choose_spec.choose
  have hI : I.token = GermKit.g j α := s.choose_spec.choose_spec
  have hP : (IPred I).token = GermKit.g j (fun k => α k → Prop) := by
    change (Arr I (fixed Prop)).token = _; rw [Arr, obj₂, Obj.token_ofToken, hI, fixed_token Prop j]; rfl
  exact fromPayload (IPred I) (GermKit.pay j (fun _ _ => b)) ((GermKit.tok_pay j _).trans hP.symm)

def IPred.fullP {I : Obj.{0}} : IPred I := constIPred I True
def IPred.emptyP {I : Obj.{0}} : IPred I := constIPred I False

def IPred.plus {I : Obj.{0}} (i : I) (s : IPred I) : IPred I := by
  let s0 := obj_single_tok I
  let j := s0.choose; let α := s0.choose_spec.choose
  have hI : I.token = GermKit.g j α := s0.choose_spec.choose_spec
  have hP : (IPred I).token = GermKit.g j (fun k => α k → Prop) := by
    change (Arr I (fixed Prop)).token = _; rw [Arr, obj₂, Obj.token_ofToken, hI, fixed_token Prop j]; rfl
  let ps := GermKit.exists_pay ((tok_payload s).trans hP)
  let rs := ps.choose; let sv := ps.choose_spec.choose
  let pi := GermKit.exists_pay ((tok_payload i).trans (hI.trans (GermKit.g_reidx rs α).symm))
  let ri := pi.choose; let iv := pi.choose_spec.choose
  let d := GermKit.pay ri.stage (fun k a => a = iv k ∨ sv (ri k) a)
  have hd : GermKit.tok d = (IPred I).token :=
    (GermKit.tok_pay ri.stage _).trans (by
      change GermKit.g ri.stage (fun k => α (rs (ri k)) → Prop) = _
      rw [GermKit.g_reidx ri (fun k => α (rs k) → Prop), GermKit.g_reidx rs (fun k => α k → Prop), hP])
  exact fromPayload (IPred I) d hd

def UnionObj (I J : Obj.{0}) : Obj.{0} :=
  Obj.ofToken (GermKit.G.map₂ Sum I.token J.token)

end Conjectures.Bsd.OraclePlateProof.Bridge

end B02InternalTools
-- ===== end Conjectures.Bsd.OraclePlateProof.B02InternalTools =====
