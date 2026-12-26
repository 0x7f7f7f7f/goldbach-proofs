import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP01OraclePartA1

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.O01FMeasure`
- `Conjectures.Bsd.OraclePlateProof.O02LedgerGame`
- `Conjectures.Bsd.OraclePlateProof.O03FlowPanel`
- `Conjectures.Bsd.OraclePlateProof.O04EnergyRound`
- `Conjectures.Bsd.OraclePlateProof.O05PicksTree`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.O01FMeasure =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/FMeasure.lean
- OAI/NumberTheory/EllipticRank/Particle/Basic.lean
- OAI/NumberTheory/EllipticRank/FQ/ShelfSpace.lean
-/

noncomputable section O01FMeasure

namespace Conjectures.Bsd.OraclePlateProof.Particle

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Finset Cardinal
open scoped Classical

-- === RankCircuits/NSA/FMeasure.lean ===
section



universe u v w
open Filter

open Classical


structure FMeasure (I : Type u) where
  eval : (I → ℝ) → ℝ
  eval_add (f g) : eval (fun i => f i + g i) = eval f + eval g
  eval_mul (a : ℝ) (f) : eval (fun i => a * f i) = a * eval f
  mono {f g} : (∀ i, f i ≤ g i) → eval f ≤ eval g
  finite_support : ∃ s : Finset I, ∀ f g, (∀ i ∈ s, f i = g i) → eval f = eval g

variable {I : Type u} {J : Type v}

namespace FMeasure

section

variable (μ : FMeasure I)

def mass := μ.eval (fun _ => 1)

@[simp] theorem eval_one : μ.eval (fun _ => 1) = μ.mass := rfl

theorem eval_const (c : ℝ) : μ.eval (fun _ => c) = μ.mass * c := by
  rw [mul_comm]
  simpa using μ.eval_mul c (fun _ => 1)

@[simp] theorem eval_zero : μ.eval (fun _ => 0) = 0 := by rw [eval_const, mul_zero]

theorem nonneg {f} (hf : ∀ i, 0 ≤ f i) : 0 ≤ μ.eval f :=
  μ.eval_zero ▸ μ.mono (f:=fun _ => 0) hf

theorem mass_nonneg : 0 ≤ μ.mass := μ.nonneg (fun _ => zero_le_one)

theorem eval_neg (f) : μ.eval (fun i => -f i) = -μ.eval f := by
  simpa using μ.eval_mul (-1) f


theorem eval_sub (f g) : μ.eval (fun i => f i - g i) = μ.eval f - μ.eval g := by
  simp only [sub_eq_add_neg, eval_add, eval_neg]

theorem eval_sum (s : Finset J) (f : I → J → ℝ) :
    μ.eval (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, μ.eval (fun i => f i j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih => simp [na, eval_add, ih]

def weight (i : I) := μ.eval fun x => if i = x then 1 else 0

theorem weight_nonneg (i : I) : 0 ≤ μ.weight i :=
  μ.nonneg (fun _ => by split; exact zero_le_one; exact le_rfl)

def supp : Finset I := μ.finite_support.choose.filter (fun i => μ.weight i ≠ 0)

theorem mem_supp_iff {i} : i ∈ μ.supp ↔ μ.weight i ≠ 0 := by
  rw [supp, Finset.mem_filter, and_iff_right_iff_imp]
  contrapose!
  intro h
  rw [weight, μ.finite_support.choose_spec _ (fun _ => 0), eval_zero]
  intro j hj
  exact ite_eq_right (fun e : i = j => h (e ▸ hj))

theorem mem_supp_iff_pos {i} : i ∈ μ.supp ↔ 0 < μ.weight i := by
  rw [mem_supp_iff, (μ.weight_nonneg i).lt_iff_ne, ne_comm]

theorem spike (i : I) (c : ℝ) :
    μ.eval (fun x => if i = x then c else 0) = μ.weight i * c := by
  rw [mul_comm, weight, ← eval_mul]
  simp [mul_ite]


theorem eval_eq (f) : μ.eval f = ∑ i ∈ μ.supp, μ.weight i * f i := by
  let s := μ.finite_support.choose
  suffices μ.eval f = ∑ i ∈ s, μ.weight i * f i by
    rw [this, supp, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by split <;> simp_all only [not_not, zero_mul])
  simp_rw [← μ.spike]
  rw [← μ.eval_sum s (fun x i => if i = x then f i else 0)]
  refine μ.finite_support.choose_spec _ _ ?_
  intro x hx
  simp [s, hx]

theorem eval_eq_of_subset {s : Finset I} (hs : μ.supp ⊆ s) (f) :
    μ.eval f = ∑ i ∈ s, μ.weight i * f i := by
  rw [eval_eq]
  exact Finset.sum_subset hs fun i _ hi => by
    rw [mem_supp_iff, not_not] at hi; rw [hi,zero_mul]

theorem mono_on {f g} (h : ∀ i ∈ μ.supp, f i ≤ g i) : μ.eval f ≤ μ.eval g := by
  rw [eval_eq, eval_eq]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))

theorem mono_on_strict {f g} (h : ∀ i ∈ μ.supp, f i ≤ g i)
    (s : ∃ i ∈ μ.supp, f i < g i) : μ.eval f < μ.eval g := by
  rw [eval_eq, eval_eq]
  obtain ⟨j,hj,v⟩ := s
  exact Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))
    ⟨j,hj,mul_lt_mul_of_pos_left v (μ.mem_supp_iff_pos.mp hj)⟩


theorem congr {f g} (h : ∀ i ∈ μ.supp, f i = g i) : μ.eval f = μ.eval g :=
  (μ.mono_on fun i hi => (h i hi).le).antisymm (μ.mono_on fun i hi => (h i hi).ge)

theorem supp_nonempty_iff : μ.supp.Nonempty ↔ 0 < μ.mass := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← μ.eval_zero, ← μ.eval_one]
    exact μ.mono_on_strict (fun _ _ => zero_le_one) ⟨i,hi,zero_lt_one⟩
  · intro h
    contrapose! h
    rw [mass, eval_eq, h]
    simp

theorem eval_comm (ν : FMeasure J) (f : I → J → ℝ) :
    μ.eval (fun i => ν.eval (f i)) = ν.eval (fun j => μ.eval (fun i => f i j)) := by
  simp_rw [μ.eval_eq, ν.eval_sum, ν.eval_mul]

theorem cs (f g : I → ℝ) :
    μ.eval (fun i => f i * g i) ^ 2 ≤
      μ.eval (fun i => f i ^ 2) * μ.eval (fun i => g i ^ 2) := by
  simp_rw [eval_eq]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

end


theorem eq_of_weight {μ ν : FMeasure I} (h : ∀ i, μ.weight i = ν.weight i) : μ = ν := by
  have e : μ.supp = ν.supp := Finset.ext fun i => by simp only [mem_supp_iff, h]
  have heval : ∀ f, μ.eval f = ν.eval f := fun f => by
    rw [eval_eq, eval_eq, e]
    simp_rw [h]
  cases μ; cases ν; congr 1; funext f; exact heval f

def count (s : Finset I) : FMeasure I where
  eval f := ∑ i ∈ s, f i
  eval_add _ _ := Finset.sum_add_distrib
  eval_mul _ _ := (Finset.mul_sum ..).symm
  mono h := Finset.sum_le_sum (fun i _ => h i)
  finite_support := ⟨s,fun _ _ => Finset.sum_congr rfl⟩

@[simp] theorem eval_count (s : Finset I) (f) :
    (count s).eval f = ∑ i ∈ s, f i := rfl

@[simp] theorem mass_count (s : Finset I) : (count s).mass = s.card := by simp [mass]

theorem weight_count (s : Finset I) (i : I) :
    (count s).weight i = if i ∈ s then 1 else 0 := by simp [weight]

@[simp] theorem supp_count (s : Finset I) : (count s).supp = s := by
  ext; simp [mem_supp_iff, weight_count]

def dirac (i : I) : FMeasure I where
  eval f := f i
  eval_add _ _ := rfl
  eval_mul _ _ := rfl
  mono h := h i
  finite_support := ⟨{i},fun _ _ h => h i (by simp)⟩

@[simp] theorem eval_dirac (i : I) (f) : (dirac i).eval f = f i := rfl
@[simp] theorem mass_dirac (i : I) : (dirac i).mass = 1 := rfl


def bind (μ : FMeasure I) (ν : I → FMeasure J) : FMeasure J where
  eval f := μ.eval (fun i => (ν i).eval f)
  eval_add _ _ := by simp only [eval_add]
  eval_mul _ _ := by simp only [eval_mul]
  mono h := μ.mono fun i => (ν i).mono h
  finite_support :=
    ⟨μ.supp.biUnion fun i => (ν i).supp,
     fun _ _ h => μ.congr fun i hi => (ν i).congr fun j hj =>
       h j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩

@[simp] theorem eval_bind (μ : FMeasure I) (ν : I → FMeasure J) (f) :
    (μ.bind ν).eval f = μ.eval (fun i => (ν i).eval f) := rfl

theorem weight_bind (μ : FMeasure I) (ν : I → FMeasure J) (j : J) :
    (μ.bind ν).weight j = μ.eval fun i => (ν i).weight j := rfl

@[simp] theorem mass_bind (μ : FMeasure I) (ν : I → FMeasure J) :
    (μ.bind ν).mass = μ.eval fun i => (ν i).mass := rfl

def map (μ : FMeasure I) (g : I → J) : FMeasure J := μ.bind fun i => dirac (g i)

@[simp] theorem eval_map (μ : FMeasure I) (g : I → J) (f) :
    (μ.map g).eval f = μ.eval (fun i => f (g i)) := rfl

@[simp] theorem mass_map (μ : FMeasure I) (g : I → J) : (μ.map g).mass = μ.mass := rfl

def prod (μ : FMeasure I) (ν : FMeasure J) : FMeasure (I × J) :=
  μ.bind fun i => ν.map (Prod.mk i)


@[simp] theorem eval_prod (μ : FMeasure I) (ν : FMeasure J) (f) :
    (μ.prod ν).eval f = μ.eval (fun i => ν.eval (fun j => f (i,j))) := rfl

@[simp] theorem mass_prod (μ : FMeasure I) (ν : FMeasure J) :
    (μ.prod ν).mass = μ.mass * ν.mass := by simp [prod, eval_const]

def density (μ : FMeasure I) (w : I → ℝ) (h : ∀ i ∈ μ.supp, 0 ≤ w i) : FMeasure I where
  eval f := μ.eval (fun i => w i * f i)
  eval_add _ _ := by simp only [mul_add, eval_add]
  eval_mul _ _ := by rw [← eval_mul]; exact congrArg _ (funext fun _ => mul_left_comm ..)
  mono k := μ.mono_on fun i hi => mul_le_mul_of_nonneg_left (k i) (h i hi)
  finite_support := ⟨μ.supp, fun _ _ e => μ.congr fun i hi => by rw [e i hi]⟩

@[simp] theorem eval_density (μ : FMeasure I) (w) (h) (f) :
    (μ.density w h).eval f = μ.eval (fun i => w i * f i) := rfl

@[simp] theorem mass_density (μ : FMeasure I) (w) (h) :
    (μ.density w h).mass = μ.eval w := by simp [mass]

theorem weight_density (μ : FMeasure I) (w) (h) (i) :
    (μ.density w h).weight i = μ.weight i * w i := by
  rw [← spike, weight, eval_density]
  refine congrArg _ (funext fun j => ?_)
  by_cases e : i = j <;> simp [e]


end FMeasure

structure FProb (I : Type u) extends FMeasure I where
  mass_eq_one : toFMeasure.mass = 1


def FMeasure.normalize (μ : FMeasure I) (h : 0 < μ.mass) : FProb I where
  toFMeasure := μ.density (fun _ => μ.mass⁻¹) (fun _ _ => (inv_pos.mpr h).le)
  mass_eq_one := by rw [mass_density, eval_const, mul_inv_cancel₀ h.ne']

theorem FMeasure.eval_normalize (μ : FMeasure I) (h : 0 < μ.mass) (f) :
    (μ.normalize h).eval f = μ.eval f / μ.mass := by
  rw [div_eq_inv_mul]
  exact μ.eval_mul _ _

namespace FProb

@[simp] theorem eval_const (P : FProb I) (c : ℝ) :
    P.eval (fun _ => c) = c := by rw [FMeasure.eval_const,mass_eq_one,one_mul]

theorem supp_nonempty (P : FProb I) : P.supp.Nonempty :=
  P.supp_nonempty_iff.mpr (by rw [P.mass_eq_one]; exact zero_lt_one)

def dirac (i : I) : FProb I := ⟨.dirac i,rfl⟩

def map (P : FProb I) (g : I → J) : FProb J :=
  ⟨P.toFMeasure.map g,P.mass_eq_one⟩

def bind (P : FProb I) (Q : I → FProb J) : FProb J :=
  ⟨P.toFMeasure.bind (fun i => (Q i).toFMeasure), by
    change P.eval (fun i => (Q i).mass) = 1
    simp_rw [(Q _).mass_eq_one]; exact P.eval_const 1⟩

def prod (P : FProb I) (Q : FProb J) : FProb (I × J) :=
  ⟨P.toFMeasure.prod Q.toFMeasure, by
    rw [FMeasure.mass_prod, P.mass_eq_one, Q.mass_eq_one, one_mul]⟩


def uniform (s : Finset I) (h : s.Nonempty) : FProb I :=
  (FMeasure.count s).normalize <| by
    rw [FMeasure.mass_count]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr h)

theorem eval_uniform (s : Finset I) (h : s.Nonempty) (f) :
    (uniform s h).eval f = (∑ i ∈ s, f i) / s.card := by
  rw [uniform, FMeasure.eval_normalize, FMeasure.eval_count, FMeasure.mass_count]

end FProb


end

-- === EllipticRank/Particle/Basic.lean ===
section


open Finset
open scoped Classical

variable {I J : Type}

theorem eval_mul_right (μ : FMeasure I) (f : I → ℝ) (a : ℝ) :
    μ.eval (fun i => f i * a) = μ.eval f * a := by
  rw [mul_comm, ← μ.eval_mul]
  exact μ.congr fun _ _ => mul_comm ..

theorem eval_le (P : FProb I) {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : P.eval f ≤ a :=
  (P.mono h).trans_eq (P.eval_const a)

theorem on_supp (μ : FMeasure I) {p : I → Prop}
    (h : ∀ f : I → ℝ, (∀ i, p i → f i = 0) → μ.eval f = 0) :
    ∀ i ∈ μ.supp, p i := by
  intro i hi
  by_contra a
  exact μ.mem_supp_iff.mp hi (h (fun j => if i = j then 1 else 0) fun j hj => ite_eq_right fun (e : i = j) => a (e ▸ hj))

theorem card_bind {μ : FMeasure I} {ν : I → FMeasure J} {n}
    (hν : ∀ i, (ν i).supp.card ≤ n) :
    (μ.bind ν).supp.card ≤ μ.supp.card * n := by
  let s := μ.supp.biUnion fun i => (ν i).supp
  have h : ∀ i ∈ (μ.bind ν).supp, i ∈ s :=
    on_supp _ fun _ hf =>
      (μ.congr fun i hi =>
        ((ν i).congr fun j hj => hf j (mem_biUnion.mpr ⟨i,hi,hj⟩)).trans
        (ν i).eval_zero).trans μ.eval_zero
  exact (card_le_card (fun i => h i)).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => hν i))

variable (I) [Fintype I] [Nonempty I]

def fair := FProb.uniform (univ : Finset I) univ_nonempty

theorem eval_fair (f) : (fair I).eval f = (∑ i, f i) / Fintype.card I :=
  (FProb.eval_uniform ..)

theorem fair_perm (e : Equiv.Perm I) (f : I → ℝ) :
    (fair I).eval f = (fair I).eval (fun i => f (e i)) := by
  rw [eval_fair,eval_fair,Equiv.sum_comp]

end

-- === EllipticRank/FQ/ShelfSpace.lean ===
section


def Space (n : ℕ) (α : Type) : Prop := #α ≤ #(Alphabet n)

namespace Space

variable {m n : ℕ} {α β : Type}

theorem mono' : Monotone (fun n => #(Alphabet n)) := by
  apply monotone_nat_of_le_succ
  intro i
  change #(Alphabet i) ≤ #(Set (Alphabet i))
  rw [mk_set]
  exact (cantor _).le

theorem infinite (n) : ℵ₀ ≤ #(Alphabet n) :=
  mk_nat ▸ mono' (Nat.zero_le n)

theorem mono (h : Space m α) (l : m ≤ n) : Space n α :=
  le_trans h (mono' l)

theorem countable [Countable α] : Space n α :=
  mk_le_aleph0.trans (infinite _)

theorem real_one : Space 1 ℝ := by
  show #ℝ ≤ #(Set ℕ)
  rw [mk_real,mk_set,mk_nat]
  exact le_rfl

theorem real : Space (n+1) ℝ := real_one.mono (by omega)

theorem sum (a : Space n α) (b : Space n β) : Space n (α ⊕ β) := by
  unfold Space
  rw [mk_sum, lift_id, lift_id]
  exact add_le_of_le (infinite _) a b

theorem prod (a : Space n α) (b : Space n β) : Space n (α × β) := by
  unfold Space
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le (infinite _) a b

theorem sigma (a : Space n α) {f : α → Type} (b : ∀ x, Space n (f x)) : Space n (Σ x, f x) := by
  unfold Space at *
  rw [mk_sigma]
  refine (sum_le_sum _ _ b).trans ?_
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le (infinite _) a le_rfl

theorem surj (f : α → β) (a : Space n α) (s : Function.Surjective f) : Space n β :=
  (mk_le_of_surjective s).trans a

theorem inj (f : α → β) (b : Space n β) (i : Function.Injective f) : Space n α :=
  (mk_le_of_injective i).trans b

theorem subtype (a : Space n α) {p : α → Prop} : Space n (Subtype p) :=
  inj _ a Subtype.val_injective

theorem list (a : Space n α) : Space n (List α) :=
  (mk_list_le_max _).trans (max_le (infinite _) a)

theorem multiset (a : Space n α) : Space n (Multiset α) :=
  surj (↑) a.list Quotient.mk_surjective

theorem set (a : Space n α) : Space (n+1) (Set α) := by
  show #(Set α) ≤ #(Set (Alphabet n))
  rw [mk_set,mk_set]
  exact power_le_power_left two_ne_zero a

theorem arrow (a : Space n α) (b : Space n β) : Space (n+1) (α → β) :=
  inj _ (a.prod b).set Function.graph_injective

end Space
end

end Conjectures.Bsd.OraclePlateProof.Particle

end O01FMeasure
-- ===== end Conjectures.Bsd.OraclePlateProof.O01FMeasure =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.O02LedgerGame =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Particle/Ledger.lean
- OAI/NumberTheory/EllipticRank/Particle/Pin.lean
- OAI/NumberTheory/EllipticRank/Particle/Joint.lean
- OAI/NumberTheory/EllipticRank/Particle/Thin.lean
- OAI/NumberTheory/EllipticRank/Particle/Separate.lean
- OAI/NumberTheory/EllipticRank/Particle/Game.lean
-/

noncomputable section O02LedgerGame

namespace Conjectures.Bsd.OraclePlateProof.Particle

open Finset
open scoped Classical

-- === EllipticRank/Particle/Ledger.lean ===
section


open Finset
open scoped Classical

abbrev Point (X : Type) := X → ℝ

structure Cell (X : Type) where
  zone : Set (Point X)
  closed : IsClosed zone
  convex : Convex ℝ zone

abbrev Ledger (X : Type) := Set (Cell X)

structure Desk (X : Type) where
  domain : Set (Point X)
  compact : IsCompact domain
  convex : Convex ℝ domain

namespace Desk

variable {X : Type} (D : Desk X)

def locus (s : Finset (Cell X)) : Set (Point X) :=
  D.domain ∩ {x | ∀ c ∈ s, x ∈ c.zone}

def Ded (L : Ledger X) (n : ℕ) (P : Point X → Prop) :=
  ∃ s : Finset (Cell X), ↑s ⊆ L ∧ s.card ≤ n ∧ ∀ x ∈ D.locus s, P x

def Viable (L : Ledger X) (n : ℕ) :=
  ¬ D.Ded L n (fun _ => False)

theorem locus_anti {s t : Finset (Cell X)} (h : s ⊆ t) :
    D.locus t ⊆ D.locus s :=
  fun _ hx => ⟨hx.1,fun _ k => hx.2 _ (h k)⟩

theorem compact_locus s : IsCompact (D.locus s) := by
  apply D.compact.inter_right
  rw [Set.ofPred_forall]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => c.closed

theorem convex_locus s : Convex ℝ (D.locus s) := by
  rintro x ⟨x0,xs⟩ y ⟨y0,ys⟩ a b ha hb h
  exact ⟨D.convex x0 y0 ha hb h,fun c hc => c.convex (xs c hc) (ys c hc) ha hb h⟩

variable {D} {L L' : Ledger X} {n m : ℕ} {P Q : Point X → Prop}

theorem Ded.implies (h : D.Ded L n P) (f : ∀ x, P x → Q x) : D.Ded L n Q :=
  let ⟨_,s,w,h⟩ := h
  ⟨_,s,w,fun x hx => f _ (h x hx)⟩

theorem Ded.mono (h : D.Ded L n P) (l : L ⊆ L') : D.Ded L' n P :=
  let ⟨_,s,w,h⟩ := h
  ⟨_,s.trans l,w,h⟩

theorem Ded.weaken (h : D.Ded L n P) (l : n ≤ m) : D.Ded L m P :=
  let ⟨_,s,w,h⟩ := h
  ⟨_,s,w.trans l,h⟩

theorem Viable.weaken (h : D.Viable L n) (l : m ≤ n) : D.Viable L m :=
  fun e => h (e.weaken l)

theorem Viable.here (h : D.Viable L n) {s : Finset (Cell X)}
    (hs : ↑s ⊆ L) (w : s.card ≤ n) : (D.locus s).Nonempty :=
  by_contradiction fun no => h ⟨_,hs,w,fun x hx => no ⟨x,hx⟩⟩

theorem Viable.witness (h : D.Viable L m) (e : D.Ded L n P) (w : n ≤ m) : ∃ x, P x :=
  by_contradiction fun no => h ((e.weaken w).implies fun x hx => no ⟨x,hx⟩)

theorem Ded.pair (h : D.Ded L n P) (g : D.Ded L m Q) :
    D.Ded L (n+m) (fun x => P x ∧ Q x) := by
  obtain ⟨s,a,b,h⟩ := h
  obtain ⟨t,c,d,g⟩ := g
  refine ⟨s ∪ t,?_,(card_union_le ..).trans (Nat.add_le_add b d),?_⟩
  · rw [coe_union]; exact Set.union_subset a c
  · exact fun x hx =>
      ⟨h x (D.locus_anti subset_union_left hx),g x (D.locus_anti subset_union_right hx)⟩

variable {J : Type}

theorem gather {F : J → Point X → Prop}
    (h : ∀ i, D.Ded L n (F i)) (s : Finset J) :
    D.Ded L (s.card*n) (fun x => ∀ i ∈ s, F i x) := by
  choose t m w p using h
  refine ⟨s.biUnion t, ?_,card_biUnion_le_card_mul _ _ _ (fun _ _ => w _), ?_⟩
  · intro c hc; obtain ⟨i,_,g⟩ := mem_biUnion.mp hc; exact m i g

  · exact fun x hx i hi => p i x (D.locus_anti (subset_biUnion_of_mem _ hi) hx)

theorem ax {c : Cell X} (h : c ∈ L) :
    D.Ded L 1 (fun x => x ∈ c.zone) :=
  ⟨{c},by simpa, by simp, fun _ hx => hx.2 _ (mem_singleton_self _)⟩

theorem fail {cs : J → Cell X} (h : ¬ D.Viable (L ∪ Set.range cs) n) :
    ∃ s : Finset J, s.card ≤ n ∧ D.Ded L n (fun x => ¬∀ i ∈ s, x ∈ (cs i).zone) := by
  obtain ⟨t,m,w,h⟩ := not_not.mp h
  let new := t.filter (· ∈ Set.range cs)
  choose index hi using fun c : new => (mem_filter.mp c.property).2
  refine ⟨univ.image index, ?_,t.filter (· ∈ L),fun _ hc => (mem_filter.mp hc).2,
    (card_filter_le ..).trans w, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    exact (card_filter_le ..).trans w
  · intro x hx hs
    refine h x ⟨hx.1,?_⟩
    intro c hc
    rcases m hc with old|add
    · exact hx.2 c (mem_filter.mpr ⟨hc,old⟩)
    · let a : new := ⟨c,mem_filter.mpr ⟨hc,add⟩⟩
      exact (show x ∈ a.val.zone by rw [← hi a]; exact hs _ (mem_image_of_mem _ (mem_univ _)))

theorem fail_one {c : Cell X} (h : ¬ D.Viable (insert c L) n) :
    D.Ded L n (fun x => x ∉ c.zone) := by
  rw [show insert c L = L ∪ Set.range (fun _ : Unit => c) by
    rw [Set.union_comm]; simp] at h
  obtain ⟨_,_,g⟩ := fail h
  exact g.implies fun _ a b => a (fun _ _ => b)

end Desk
end


-- === EllipticRank/Particle/Pin.lean ===
section


open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

def Pins (D : Desk X) (L : Ledger X) (s : Finset X) (v : Point X) :=
  D.Ded L 1 (fun x => ∀ f ∈ s, x f = v f)

theorem pin {s : Finset X} {n} (h : D.Viable L ((s.card+1)*n)) :
    ∃ M, L ⊆ M ∧ D.Viable M n ∧ ∃ v, D.Pins M s v := by
  let p : Point X →ₗ[ℝ] (s → ℝ) :=
    ⟨⟨fun x i => x i, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have cp : Continuous p := continuous_pi (fun i => continuous_apply _)
  let T := {t : Finset (Cell X) // ↑t ⊆ L ∧ t.card ≤ n}
  let F (t : T) := p '' D.locus t.val
  have : (⋂ t, F t).Nonempty := by
    refine Convex.helly_theorem_compact'
      (fun _ => (D.convex_locus _).linear_image p)
      (fun _ => (D.compact_locus _).image cp) ?_
    intro I w
    replace w : I.card ≤ s.card + 1 := by simpa using w
    let a := I.biUnion Subtype.val
    obtain ⟨x,hx⟩ := h.here (s := a)
      (fun _ hc =>
        let ⟨t,_,g⟩ := mem_biUnion.mp hc
        t.property.1 g)
      ((card_biUnion_le_card_mul _ _ _ (fun t _ => t.property.2)).trans
        (Nat.mul_le_mul_right _ w))

    exact ⟨p x,Set.mem_iInter₂.mpr (fun t ht =>
      ⟨x,D.locus_anti (subset_biUnion_of_mem _ ht) hx,rfl⟩)⟩
  obtain ⟨v,hv⟩ := this
  let c : Cell X :=
    ⟨p ⁻¹' {v},isClosed_singleton.preimage cp,(convex_singleton _).linear_preimage p⟩
  obtain ⟨z,_,ez⟩ := Set.mem_iInter.mp hv ⟨∅,by simp, by simp⟩
  refine ⟨insert c L,Set.subset_insert _ _,?_,z,?_⟩
  · by_contra no
    obtain ⟨t,m,w,g⟩ := fail_one no
    obtain ⟨x,hx,e⟩ := Set.mem_iInter.mp hv ⟨t,m,w⟩
    exact g x hx e
  · exact (ax (Set.mem_insert c L)).implies fun x e f hf =>
      congrFun ((show p x = v from e).trans ez.symm) ⟨f,hf⟩

end Desk
end


-- === EllipticRank/Particle/Joint.lean ===
section


open Finset
open scoped Classical

open Function
variable {I C : Type} [Nonempty C]

theorem partial_joint (s : Finset I) :
    ∃ p : (I → FProb C) → FProb (I → C),
    (∀ x y, (∀ i ∈ s, x i = y i) → p x = p y) ∧
    ∀ i ∈ s, ∀ x y, (∀ j, j ≠ i → x j = y j) → ∀ f,
      (p x).eval f = (x i).eval (fun c => (p y).eval (fun a => f (update a i c))) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => .dirac (Classical.ofNonempty),fun _ _ _ => rfl,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨p,ep,hp⟩ := ih
    refine ⟨fun x => (x k).bind (fun c => (p x).map (fun a => update a k c)), ?_, ?_⟩
    · intro x y h
      dsimp only
      rw [ep x y (fun i hi => h i (mem_insert_of_mem hi)),h k (mem_insert_self ..)]
    intro i hi x y h f
    change (x k).eval (fun c => (p x).eval (fun a => f (update a k c))) =
      (x i).eval (fun c => (y k).eval (fun d =>
        (p y).eval (fun a => f (update (update a k d) i c))))
    obtain rfl|hi := mem_insert.mp hi
    · rw [ep x y (fun j hj => h j (by rintro rfl; contradiction))]
      simp
    have hne : k ≠ i := by rintro rfl; contradiction
    rw [h k hne]
    rw [(x i).eval_comm]

    refine (y k).congr fun d _ => ?_
    rw [hp i hi x y h]
    simp only [update_comm hne]

variable [Fintype I]

def joint : (I → FProb C) → FProb (I → C) := (partial_joint univ).choose

theorem resample (x y : I → FProb C) (i) (h : ∀ j, j ≠ i → x j = y j) (f) :
    (joint x).eval f = (x i).eval (fun c => (joint y).eval (fun a => f (update a i c))) :=
  (partial_joint univ).choose_spec.2 _ (mem_univ _) _ _ h _

theorem supported (x : I → FProb C) (i) : ∀ a ∈ (joint x).supp, a i ∈ (x i).supp := by
  refine on_supp _ fun f h => ?_
  rw [resample x x i (fun _ _ => rfl), ← (x i).eval_zero]
  refine (x i).congr fun c hc => ?_
  rw [← (joint x).eval_zero]
  exact (joint x).congr fun _ _ => h _ (by simpa)

end


-- === EllipticRank/Particle/Thin.lean ===
section


open Finset
open scoped Classical

theorem thin {I K : Type} [Fintype K] (P : FProb I) (tests : K → I → ℝ) :
    ∃ Q : FProb I, Q.supp ⊆ P.supp ∧ Q.supp.card ≤ Fintype.card K + 1 ∧
      ∀ k, Q.eval (tests k) = P.eval (tests k) := by
  let x (i : I) (k : K) := tests k i
  have hx : (∑ i ∈ P.supp, P.weight i • x i) ∈ convexHull ℝ (x '' ↑P.supp) := by
    refine (convex_convexHull ..).sum_mem (fun _ _ => P.weight_nonneg _) ?_
      (fun _ h => subset_convexHull ℝ _ ⟨_,h,rfl⟩)
    simpa using (P.eval_eq (fun _ => 1)).symm.trans P.mass_eq_one
  obtain ⟨J,_,z,w,hz,hind,hpos,hone,e⟩ := eq_pos_convex_span_of_mem_convexHull hx
  choose i hi he using fun j => hz (Set.mem_range_self j)
  let μ := (FMeasure.count univ).density w (fun j _ => (hpos j).le)
  let Q : FProb I := ⟨μ.map i, by simpa [μ]⟩
  have hs : ∀ n ∈ Q.supp, n ∈ univ.image i :=
    on_supp _ fun _ h =>
      (μ.congr fun _ _ => h _ (mem_image_of_mem _ (mem_univ _))).trans μ.eval_zero

  refine ⟨Q,?_,?_,?_⟩
  · intro n hn
    obtain ⟨_,_,rfl⟩ := mem_image.mp (hs n hn)
    exact hi _
  · refine (card_le_card fun n => hs n).trans (card_image_le.trans ?_)
    simpa using hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  · intro k
    rw [P.eval_eq]
    rw [← funext he] at e
    simpa [Q,μ,x, sum_apply] using congrFun e k

end


-- === EllipticRank/Particle/Separate.lean ===
section


open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}


private theorem orthant {I : Type} [Fintype I] (s : Set (I → ℝ))
    (ns : s.Nonempty) (cs : Convex ℝ s) (ks : IsCompact s)
    (h : ∀ f ∈ s, ¬ ∀ i, f i ≤ 0) :
    ∃ p : FProb I, ∀ f ∈ s, 0 < p.eval f := by
  have d : Disjoint (Set.Iic 0) s := Set.disjoint_left.mpr fun _ hf g => h _ g hf
  obtain ⟨φ,u,v,hu,lt,hv⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic cs ks d
  have pu : 0 < u := by simpa using hu 0 (by simp)
  have pos (f) (hf : f ∈ s) := pu.trans (lt.trans (hv _ hf))
  have mono {f g : I → ℝ} (le : ∀ i, f i ≤ g i) : φ f ≤ φ g := by
    by_contra! h
    have p : 0 < φ (f - g) := by rw [map_sub]; linarith
    have := hu ((u/φ (f-g)) • (f-g)) (fun i =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le i)))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ p.ne'] at this
    exact lt_irrefl _ this

  let μ : FMeasure I :=
    ⟨φ, φ.map_add, fun a f => map_smul φ a f, mono,
      univ,fun _ _ h => congrArg φ (funext fun i => h i (mem_univ _))⟩
  have mass : 0 < μ.mass := by
    apply μ.supp_nonempty_iff.mp
    by_contra! e
    obtain ⟨f,hf⟩ := ns
    have h : 0 < μ.eval f := pos _ hf
    simp [μ.eval_eq,e] at h
  exact ⟨μ.normalize mass,fun f hf => by rw [μ.eval_normalize]; exact div_pos (pos _ hf) mass⟩

variable {I : Type}

theorem separate [Fintype I] (p : Point X →ₗ[ℝ] (I → ℝ)) (cp : Continuous p)
    {n} (v : D.Viable L n) (h : D.Ded L n (fun x => ¬ ∀ i, p x i ≤ 0)) :
    ∃ P : FProb I, D.Ded L n (fun x => 0 < P.eval (p x)) := by
  obtain ⟨s,m,w,h⟩ := h
  obtain ⟨P,e⟩ := orthant _ ((v.here m w).image p)
    ((D.convex_locus _).linear_image p)
    ((D.compact_locus _).image cp)
    (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
  exact ⟨P,s,m,w,fun _ hx => e _ ⟨_,hx,rfl⟩⟩

end Desk
end


-- === EllipticRank/Particle/Game.lean ===
section


open Finset
open scoped Classical

structure Budget (e M : ℝ) (n R : ℕ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  one : 1 ≤ M
  two : 2 ≤ R
  many : n ≤ R
  detail : 16*n*M ≤ e*R

structure Game where
  I : Type
  C : Type
  [finite : Fintype I]
  [species : Nonempty I]
  [choices : Nonempty C]
  R : ℕ
  e : ℝ
  M : ℝ
  ok : Budget e M (Fintype.card I) R
  challenge : (I → C) → I → FMeasure C
  sparse a i : (challenge a i).supp.card ≤ R
  one a : ∑ i, (challenge a i).mass = 1


namespace Game

instance instGameFinite (g : Game) : Fintype g.I := g.finite
instance instGameSpecies (g : Game) : Nonempty g.I := g.species
instance instGameChoices (g : Game) : Nonempty g.C := g.choices

variable (g : Game)

abbrev n := Fintype.card g.I
abbrev Row := g.I → g.C
abbrev Cost := g.I → g.C → ℝ
abbrev Plan := FProb g.Row
abbrev Lots := g.I → FProb g.C
abbrev Tape := ℕ → g.Lots

theorem Mpos : 0 < g.M := lt_of_lt_of_le zero_lt_one g.ok.one

instance : NeZero g.R := ⟨(show 0 < g.R from lt_of_lt_of_le (by decide) g.ok.two).ne'⟩

def Box (w : g.Cost) := ∀ i c, w i c ∈ Set.Icc 1 g.M

def hit (i : g.I) (a : g.Row) := (g.challenge a i).mass

theorem hit_nonneg i a : 0 ≤ g.hit i a := (g.challenge ..).mass_nonneg

theorem hit_le i a : g.hit i a ≤ 1 :=
  (single_le_sum (fun j _ => g.hit_nonneg j a) (mem_univ i)).trans_eq (g.one a)

def incur (w : g.Cost) (a : g.Row) := ∑ i, g.hit i a * w i (a i)

def rival (w : g.Cost) (a : g.Row) := ∑ i, (g.challenge a i).eval (w i)

def Claim (w : g.Cost) (a : g.Row) :=
  (1+g.e) * g.rival w a ≤ g.incur w a

def Q (y : g.Lots) (i : g.I) (c : g.C) :=
  (joint y).eval fun a => g.hit i (Function.update a i c)

theorem Q_nonneg y i c : 0 ≤ g.Q y i c :=
  (joint y).nonneg (fun _ => g.hit_nonneg _ _)

theorem Q_le y i c : g.Q y i c ≤ 1 := eval_le _ fun _ => g.hit_le _ _

theorem eval_Q (y : g.Lots) i : (y i).eval (g.Q y i) = (joint y).eval (g.hit i) :=
  (resample y y i (fun _ _ => rfl) _).symm

theorem eq_Q (x y : g.Lots) (i) (h : ∀ j, j ≠ i → x j = y j) : g.Q x i = g.Q y i := by
  funext c
  unfold Q
  rw [resample x y i h]
  simp

theorem incur_joint (y : g.Lots) (w : g.Cost) :
    (joint y).eval (g.incur w) = ∑ i, (y i).eval (fun c => g.Q y i c * w i c) := by
  unfold incur
  rw [FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [resample y y i (fun _ _ => rfl)]
  simp only [Function.update_self, eval_mul_right]
  rfl

end Game
end


end Conjectures.Bsd.OraclePlateProof.Particle

end O02LedgerGame
-- ===== end Conjectures.Bsd.OraclePlateProof.O02LedgerGame =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.O03FlowPanel =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Particle/Flow.lean
- OAI/NumberTheory/EllipticRank/Particle/Design.lean
- OAI/NumberTheory/EllipticRank/Particle/Bill.lean
- OAI/NumberTheory/EllipticRank/Particle/Certificate.lean
- OAI/NumberTheory/EllipticRank/Particle/Panel.lean
-/

noncomputable section O03FlowPanel

namespace Conjectures.Bsd.OraclePlateProof.Particle

open Finset
open scoped Classical

-- === EllipticRank/Particle/Flow.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

def arrivals (D : g.Plan) i := D.toFMeasure.bind fun a => g.challenge a i

def rise (x : g.Lots) (D : g.Plan) (i : g.I) (μ : FMeasure g.C) : FMeasure g.C :=
  let keep := μ.density (fun c => 1 - g.Q x i c) (fun _ _ => sub_nonneg.mpr (g.Q_le ..))
  -- sum as bind (also cf MeasureOps)
  (FMeasure.count univ).bind fun b : Bool => if b then keep else g.arrivals D i

theorem eval_rise x D i μ f :
    (g.rise x D i μ).eval f =
      μ.eval (fun c => (1-g.Q x i c)*f c) + (g.arrivals D i).eval f := by
  simp [rise]

def advance (x : g.Lots) : g.Lots := fun i =>
  ⟨g.rise x (joint x) i (x i).toFMeasure, by
    rw [FMeasure.mass, g.eval_rise]
    simp only [mul_one, FMeasure.eval_sub, FProb.eval_const,g.eval_Q]
    exact sub_add_cancel _ _⟩

def seed : FProb g.C := .dirac Classical.ofNonempty

def x : g.Tape
  | 0 => fun _ => g.seed
  | t+1 => g.advance (x t)

abbrev q t := g.Q (g.x t)
abbrev dense t := joint (g.x t)

def float (D : ℕ → g.Plan) : ℕ → g.I → FMeasure g.C
  | 0 => fun _ => g.seed.toFMeasure
  | t+1 => fun i => g.rise (g.x t) (D t) i (float D t i)

theorem card_rise x D i μ :
    (g.rise x D i μ).supp.card ≤ μ.supp.card + D.supp.card*g.R := by
  have h : ∀ c ∈ (g.rise x D i μ).supp, c ∈ μ.supp ∪ (g.arrivals D i).supp := by
    refine on_supp _ fun f hf => ?_
    rw [eval_rise]
    exact add_eq_zero_iff_eq_neg.mpr (by
      rw [show (g.arrivals D i).eval f = 0 from ((g.arrivals D i).congr
        (fun _ h => hf _ (mem_union_right _ h))).trans (FMeasure.eval_zero _), neg_zero]
      refine (μ.congr ?_).trans μ.eval_zero
      intro c hc; rw [hf c (mem_union_left _ hc),mul_zero])
  exact (card_le_card (fun c => h c)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_bind (fun a => g.sparse a i)) _))

theorem card_float (D : ℕ → g.Plan) (d : ℕ)
    (h : ∀ t, t < g.R → (D t).supp.card ≤ d)
    (t) (ht : t ≤ g.R) (i) :
    (g.float D t i).supp.card ≤ 1+t*(d*g.R) := by
  induction t with
  | zero =>
    have : g.seed.supp = {Classical.ofNonempty} := by
      ext; simp [FMeasure.mem_supp_iff,seed,FProb.dirac,FMeasure.weight]
    rw [float,this]; simp
  | succ t ih =>
    rw [float,Nat.succ_mul,← add_assoc]

    exact (g.card_rise ..).trans (Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (h t ht)))

theorem due (t : ℕ) (i) (f : g.C → ℝ) :
    ∃ F : ℕ → g.Row → ℝ, ∀ D : ℕ → g.Plan,
      (∀ s, s < t → (D s).eval (F s) = (g.dense s).eval (F s)) →
      (g.float D t i).eval f = (g.x t i).eval f := by
  induction t generalizing f with
  | zero => exact ⟨0,fun _ _ => by rw [float,x]⟩
  | succ t ih =>
    obtain ⟨F,h⟩ := ih (fun c => (1-g.q t i c)*f c)
    refine ⟨fun s => if s = t then (fun a => (g.challenge a i).eval f) else F s,fun D hD => ?_⟩
    rw [float,x]
    change _ = (g.rise _ _ _ _).eval f
    rw [eval_rise,eval_rise]
    refine congrArg₂ (·+·) (h D (fun s hs => ?_)) ?_
    · simpa only [ite_eq_right hs.ne] using hD s (by omega)
    · have := hD t (by omega)
      simp at this; exact this

end Game
end


-- === EllipticRank/Particle/Design.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

abbrev S := Fin (g.R^2)
abbrev Torus := ZMod (g.R^3)
abbrev V := g.Torus × g.Torus

theorem card_S : Fintype.card g.S = g.R^2 := Fintype.card_fin _

theorem card_V : Fintype.card g.V = g.R^6 := by
  rw [Fintype.card_prod,ZMod.card]
  ring

private theorem inject {z : ℤ} (h : (z : g.Torus) = 0) (hz : |z| < (g.R:ℤ)^3) :
    z = 0 := by
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  by_contra e
  exact hz.not_ge (by simpa using Int.le_of_dvd (abs_pos.mpr e) (show ((g.R^3 : ℕ) : ℤ) ∣ |z| by simpa using d))

def slot (i : g.I) : ℤ := ((Fintype.equivFin g.I) i).val

private theorem slot_inj : Function.Injective g.slot :=
  fun _ _ h => (Fintype.equivFin g.I).injective (Fin.ext (Int.ofNat_inj.mp h))

private theorem slot_bound i j : |g.slot i - g.slot j| < (g.R : ℤ) := by
  have := g.ok.many
  unfold slot; rw [abs_lt]; omega

private theorem torus_inj : Function.Injective (fun i => (g.slot i : g.Torus)) := by
  intro i j h
  refine g.slot_inj (sub_eq_zero.mp (g.inject ?_ ?_))
  · rw [Int.cast_sub, sub_eq_zero]
    exact h
  · exact (g.slot_bound ..).trans_le (le_self_pow₀ (by have := g.ok.two; omega) (by decide))

def visit (b : g.S) (i : g.I) : Equiv.Perm g.V :=
  Equiv.addRight ((g.slot i : g.Torus), (b.val : g.Torus) * (g.slot i : g.Torus))

def line (b : g.S) (u : g.V) (i : g.I) : g.V := g.visit b i u

theorem line_inj b u : Function.Injective (g.line b u) :=
  fun _ _ h => g.torus_inj (add_left_cancel (congrArg Prod.fst h))

def ray (v : g.V) (i) (b) := g.line b ((g.visit b i).symm v)

theorem ray_inj v i b : Function.Injective (g.ray v i b) := g.line_inj ..

@[simp] theorem ray_at v i b : g.ray v i b i = v := Equiv.apply_symm_apply ..

private theorem ray_eq (v : g.V) (i b j) :
    g.ray v i b j =
      (v.1 + (g.slot j - g.slot i),
       v.2 + (b.val : g.Torus) * (g.slot j - g.slot i)) := by
  simp [ray,line,visit,Prod.ext_iff]
  constructor <;> ring

theorem incident (v : g.V) (i) {b b'} (hne : b ≠ b') {j k}
    (h : g.ray v i b j = g.ray v i b' k) :
    g.ray v i b j = v := by
  simp only [ray_eq, Prod.mk.injEq, add_right_inj] at h
  have : j = k := g.torus_inj (sub_left_inj.mp h.1)
  subst k
  have e : ((b.val:ℤ)-b'.val) * (g.slot j - g.slot i) = 0 := by
    apply g.inject
    · push_cast
      rw [sub_mul,sub_eq_zero]
      exact h.2
    · have : |(b.val:ℤ) - b'.val| < ((g.R^2 : ℕ) : ℤ) := by rw [abs_lt]; omega
      rw [abs_mul,pow_succ (g.R : ℤ) 2]
      exact mul_lt_mul'' (by simpa using this) (g.slot_bound ..) (abs_nonneg _) (abs_nonneg _)
  have d := (mul_eq_zero.mp e).resolve_left (by intro hz; apply hne; exact Fin.ext (by omega))
  rw [g.slot_inj (sub_eq_zero.mp d), ray_at]

end Game
end


-- === EllipticRank/Particle/Bill.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

def bill (y : g.Tape) (w : g.Cost) :=
  ∑ t ∈ range g.R, ∑ i, (y t i).eval (fun c => g.q t i c * w i c)

theorem bill_mono (y) {w z : g.Cost} (h : ∀ i c, w i c ≤ z i c) :
    g.bill y w ≤ g.bill y z :=
  sum_le_sum fun t _ => sum_le_sum fun i _ => (y t i).mono fun c =>
    mul_le_mul_of_nonneg_left (h i c) (g.Q_nonneg ..)

theorem bill_flat {y : g.Tape}
    (h : ∀ t, t < g.R → ∀ i, (y t i).eval (g.q t i) = (g.x t i).eval (g.q t i)) (z : ℝ) :
    g.bill y (fun _ _ => z) = g.R*z := by
  rw [show (g.R:ℝ)*z = ∑ _t ∈ range g.R, z by simp]
  refine sum_congr rfl fun t ht => ?_
  simp only [eval_mul_right, h t (mem_range.mp ht), q, g.eval_Q, ← sum_mul]
  rw [← FMeasure.eval_sum _ univ (fun a i => g.hit i a)]
  simp [hit,g.one,FProb.mass_eq_one]

private def wealth (D : ℕ → g.Plan) (w : g.Cost) t :=
  ∑ i, (g.float D t i).eval (w i)

private theorem telescope {y : g.Tape} {D : ℕ → g.Plan}
    (h : ∀ t, t < g.R → ∀ i, (y t i).toFMeasure = g.float D t i) (w : g.Cost) :
    g.bill y w =
      ∑ t ∈ range g.R, (D t).eval (g.rival w) -
        (g.wealth D w g.R - g.wealth D w 0) := by
  rw [← sum_range_sub (g.wealth D w), ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  unfold rival wealth
  rw [FMeasure.eval_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h t (mem_range.mp ht),float,eval_rise]
  simp only [sub_mul, one_mul, FMeasure.eval_sub, q, arrivals, FMeasure.eval_bind]
  ring

theorem bill_float {y : g.Tape} {D : ℕ → g.Plan}
    (h : ∀ t, t < g.R → ∀ i, (y t i).toFMeasure = g.float D t i) {w : g.Cost}
    (hw : g.Box w) :
    g.bill y w ≤ ∑ t ∈ range g.R, (D t).eval (g.rival w) + g.n*g.M := by
  have endpt : 0 ≤ g.wealth D w g.R :=
    sum_nonneg fun i _ => (g.float D _ i).nonneg fun c => zero_le_one.trans (hw i c).1
  have start : g.wealth D w 0 ≤ g.n*g.M := by
    rw [show (g.n:ℝ)*g.M = ∑ _i : g.I, g.M by simp [n]]
    refine sum_le_sum fun i _ => ?_
    rw [float]; exact eval_le _ fun c => (hw i c).2
  rw [g.telescope h]
  linarith

end Game
end


-- === EllipticRank/Particle/Certificate.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

def Cert (B : ℝ) (N : ℕ) (y : g.Tape) :=
  (∀ t, t < g.R → ∀ i, (y t i).supp.card ≤ N) ∧
  ∃ docket : Finset g.Row, docket.card ≤ N ∧
    ∀ w, g.Box w → (∀ a ∈ docket, g.Claim w a) → g.bill y w ≤ g.R*B

def Can (B : ℝ) (H : ℕ) :=
  ∀ {K : Type} [Fintype K] (f : K → ℕ → g.I → g.C → ℝ),
    ∃ y : g.Tape,
      g.Cert B ((Fintype.card K + 1)*H) y ∧
      ∀ t, t < g.R → ∀ i k, (y t i).eval (f k t i) = (g.x t i).eval (f k t i)

theorem can_zero : g.Can (g.M + 1/2) g.R := by
  intro K _ f
  choose y _ h e using fun t i => thin (g.x t i)
    (fun k : Option K => k.elim (g.q t i) (fun j => f j t i))
  refine ⟨y,⟨?_,∅,by simp, fun w hw _ => ?_⟩, fun t _ i k => e _ _ (some k)⟩
  · intro t _ i
    refine (h t i).trans ?_
    rw [Fintype.card_option]
    nlinarith [g.ok.two]
  · rw [← g.bill_flat (fun t _ i => e t i none)]
    exact g.bill_mono _ fun i c => (hw i c).2.trans (le_add_of_nonneg_right (by norm_num))

theorem finish {B H} (can : g.Can B H) (lt : B < 1) :
    ∃ docket : Finset g.Row, docket.card ≤ 2*H ∧
      ∀ w, g.Box w → (∀ a ∈ docket, g.Claim w a) → False := by
  obtain ⟨y,⟨-,d,h,c⟩,e⟩ := can (fun _ : Unit => g.q)
  refine ⟨d,h,fun w hw hd => ?_⟩
  have h₁ := g.bill_mono y (w := fun _ _ => 1) fun i u => (hw i u).1
  rw [g.bill_flat (fun t ht i => e _ ht _ ())] at h₁
  exact lt.not_ge ((le_of_mul_le_mul_left (h₁.trans (c w hw hd)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))))

end Game
end


-- === EllipticRank/Particle/Panel.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

abbrev Panel := g.V → g.Tape

def sight (y : g.Panel) (t : ℕ) (b : g.S) (u : g.V) : g.Lots :=
  fun i => y (g.line b u i) t i

def exhibit (y : g.Panel) (t : ℕ) (b : g.S) (u : g.V) : g.Plan :=
  joint (g.sight y t b u)

abbrev through (v : g.V) (i) (b) := (g.visit b i).symm v

@[simp] theorem line_through v i b :
    g.line b (g.through v i b) i = v := g.ray_at ..

theorem install {H B} (can : g.Can B H)
    {K : Type} [Fintype K] (F : ℕ → g.S → g.V → K → g.Row → ℝ)
    (y : g.Panel) (v : g.V) (hv : y v = g.x) :
    ∃ z : g.Panel, (∀ u, u ≠ v → z u = y u) ∧
      g.Cert B ((Fintype.card g.S * Fintype.card K + 1)*H) (z v) ∧
      ∀ t, t < g.R → ∀ b u k,
        (g.exhibit z t b u).eval (F t b u k) =
        (g.exhibit y t b u).eval (F t b u k) := by
  obtain ⟨x,c,e⟩ := can (fun bk : g.S × K => fun t i c =>
    let u := g.through v i bk.1
    (g.exhibit y t bk.1 u).eval
      (fun a => (F t bk.1 u bk.2) (Function.update a i c)))

  let z := Function.update y v x
  have zv : z v = x := Function.update_self ..
  have off u (h : u ≠ v) : z u = y u := Function.update_of_ne h ..
  refine ⟨z,off,by rw [zv, ← Fintype.card_prod]; exact c,?_⟩
  intro t ht b u k
  unfold exhibit
  by_cases h : ∀ i, g.line b u i ≠ v
  · have : g.sight z t b u = g.sight y t b u := by
      funext i; unfold sight; rw [off _ (h i)]
    rw [this]
  push Not at h
  obtain ⟨i,h⟩ := h
  have huo : u = g.through v i b :=
    (g.visit b i).injective (h.trans (g.line_through ..).symm)
  have hxy j (hne : j ≠ i) : g.sight z t b u j = g.sight y t b u j := by
    unfold sight
    rw [off _ (fun hh => hne (g.line_inj b u (hh.trans h.symm)))]
  rw [resample _ _ i hxy]
  conv => rhs; rw [resample _ (g.sight y t b u) i (fun _ _ => rfl)]
  have hzx : g.sight z t b u i = x t i := by rw [sight,h,zv]
  have hyx : g.sight y t b u i = g.x t i := by rw [sight,h,hv]
  rw [hzx,hyx,huo]
  exact e t ht i (b,k)

def err (y : g.Panel) t v i b c :=
  g.Q (g.sight y t b (g.through v i b)) i c - g.q t i c

def cross (y : g.Panel) t v i b d :=
  (y v t i).eval (fun c => g.err y t v i b c * g.err y t v i d c)

theorem cross_comm (y : g.Panel) t v i b d :
    g.cross y t v i b d = g.cross y t v i d b :=
  (y v t i).congr (fun _ _ => mul_comm ..)

def polar (y : g.Panel) t (b : g.S) (u : g.V) (i : g.I) (d : g.S) (a : g.Row) :=
  (g.hit i a - g.q t i (a i)) * g.err y t (g.line b u i) i d (a i)

theorem eval_polar (y : g.Panel) t v i b d :
    (g.exhibit y t b (g.through v i b)).eval (g.polar y t b (g.through v i b) i d) =
      g.cross y t v i b d := by
  unfold exhibit polar
  rw [resample _ (g.sight y _ _ _) i (fun _ _ => rfl)]
  have : g.sight y t b (g.through v i b) i = y v t i := by rw [sight,line_through]
  simp only [this,Function.update_self,line_through,eval_mul_right,
    FMeasure.eval_sub,FProb.eval_const]
  rfl

def Diagonal (y : g.Panel) :=
  ∀ t, t < g.R → ∀ v i b d, b ≠ d → g.cross y t v i b d = 0

theorem polar_step (y z : g.Panel) (p : g.V)
    (off : ∀ v, v ≠ p → z v = y v)
    (diag : g.Diagonal y)
    (keep : ∀ t, t < g.R → ∀ b u i d,
      (g.exhibit z t b u).eval (g.polar y t b u i d) =
        (g.exhibit y t b u).eval (g.polar y t b u i d)) :
    g.Diagonal z := by
  intro t ht v i
  have one (b d) (ne : b ≠ d) (h : ∀ j, j ≠ i → g.ray v i d j ≠ p) :
      g.cross z t v i b d = 0 := by
    have e : g.err z t v i d = g.err y t v i d := by
      unfold err
      rw [g.eq_Q _ (g.sight y t d (g.through v i d)) i]
      intro j hj
      unfold sight
      rw [off (g.line d (g.through v i d) j) (h j hj)]
    have e' : g.polar z t b (g.through v i b) i d = g.polar y t b (g.through v i b) i d := by
      unfold polar; rw [line_through,e]
    rw [← eval_polar,e',keep _ ht, eval_polar]
    exact diag t ht v i b d ne
  intro b d ne
  by_cases h : ∀ j, j ≠ i → g.ray v i d j ≠ p
  · exact one b d ne h
  push Not at h
  obtain ⟨j,_,h⟩ := h
  rw [cross_comm]
  refine one d b ne.symm (fun k kn hk => kn (g.ray_inj v i b ?_))
  rw [g.incident v i ne (hk.trans h.symm),ray_at]

def vertexWidth (d H : ℕ) := (g.R^2 * (d + g.n*g.R^2) + 1)*H

def Tested {K : Type} (F : ℕ → K → g.Row → ℝ) (y : g.Panel) :=
  ∀ t, t < g.R → ∀ b u k,
    (g.exhibit y t b u).eval (F t k) = (g.dense t).eval (F t k)

theorem panel {H B} (can : g.Can B H)
    {K : Type} [Fintype K] (F : ℕ → K → g.Row → ℝ) :
    ∃ y : g.Panel,
      g.Diagonal y ∧ g.Tested F y ∧
      ∀ v, g.Cert B (g.vertexWidth (Fintype.card K) H) (y v) := by
  let cert := g.Cert B (g.vertexWidth (Fintype.card K) H)
  suffices ∀ s : Finset g.V, ∃ y : g.Panel,
      g.Diagonal y ∧ g.Tested F y ∧
      (∀ v ∈ s, cert (y v)) ∧ (∀ v ∉ s, y v = g.x) from
    let ⟨_,d,t,c,_⟩ := this univ
    ⟨_,d,t,fun v => c v (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => g.x, ?_,fun _ _ _ _ _ => rfl,by simp,fun _ _ => rfl⟩
    intro t ht v i b d ne
    unfold cross
    unfold err sight q; simp
  | @insert p s hp ih =>
    obtain ⟨y,diag,test,c,pre⟩ := ih
    obtain ⟨z,off,a,k⟩ := g.install can (fun t b u (j : K ⊕ g.I × g.S) =>
      j.elim (F t) (fun id => g.polar y t b u id.1 id.2)) y p (pre p hp)
    rw [Fintype.card_sum,Fintype.card_prod,card_S] at a
    refine ⟨z,g.polar_step y z p off diag
      (fun t ht b u i d => k t ht b u (.inr (i,d))),
      fun t ht b u j => (k t ht b u (.inl j)).trans (test t ht b u j), ?_,?_⟩
    · intro v hv
      obtain rfl|h := mem_insert.mp hv
      · exact a
      · rw [off _ (by rintro rfl; contradiction)]
        exact c v h
    · intro v hv
      simp only [mem_insert,not_or] at hv
      rw [off v hv.1,pre v hv.2]

end Game
end


end Conjectures.Bsd.OraclePlateProof.Particle

end O03FlowPanel
-- ===== end Conjectures.Bsd.OraclePlateProof.O03FlowPanel =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.O04EnergyRound =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Particle/Energy.lean
- OAI/NumberTheory/EllipticRank/Particle/Scatter.lean
- OAI/NumberTheory/EllipticRank/Particle/Widths.lean
- OAI/NumberTheory/EllipticRank/Particle/Round.lean
-/

noncomputable section O04EnergyRound

namespace Conjectures.Bsd.OraclePlateProof.Particle

open Finset
open scoped Classical

-- === EllipticRank/Particle/Energy.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

theorem Rpos : 0 < (g.R : ℝ) := by exact_mod_cast (show 0 < g.R by have := g.ok.two; omega)

variable (y : g.Panel)

theorem err_bound (t v i b c) : (g.err y t v i b c)^2 ≤ 1 := by
  rw [← sq_abs,← one_pow 2]
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold err
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (g.Q_nonneg ..)).trans (g.Q_le ..),
    (sub_le_self _ (g.Q_nonneg ..)).trans (g.Q_le ..)⟩

def offset (t v i c) := (fair g.S).eval (fun b => g.err y t v i b c)

theorem variance (h : g.Diagonal y) {t} (ht : t < g.R) (v i) :
    (y v t i).eval (fun c => g.offset y t v i c ^ 2) ≤ 1 / (g.R:ℝ)^2 := by
  have eq c : g.offset y t v i c ^ 2 =
      (fair g.S).eval (fun b => (fair g.S).eval
        (fun d => g.err y t v i b c * g.err y t v i d c)) := by
    simp only [FMeasure.eval_mul, eval_mul_right, offset, pow_two]
  simp_rw [eq]
  rw [FMeasure.eval_comm]
  refine eval_le _ (fun b => ?_)
  rw [FMeasure.eval_comm,eval_fair]
  change (∑ d, g.cross y t v i b d)/_ ≤ _
  rw [card_S,Nat.cast_pow,sum_eq_single b]
  · exact div_le_div_of_nonneg_right (eval_le _ (fun c => by
      simpa only [pow_two] using g.err_bound y t v i b c)) (sq_nonneg _)
  · exact fun _ _ hd => h t ht v i _ _ hd.symm
  · simp

variable {w : g.Cost}

theorem error (h : g.Diagonal y) {t} (ht : t < g.R) (v i)
    (hw : g.Box w) :
    (y v t i).eval (fun c => g.offset y t v i c * w i c) ≤ g.M / g.R := by
  apply le_of_sq_le_sq _ (div_nonneg g.Mpos.le g.Rpos.le)
  refine ((y v t i).cs _ _).trans ?_
  rw [div_pow,div_eq_inv_mul,← one_div]
  exact mul_le_mul (g.variance y h ht v i)
    (eval_le _ (fun c => pow_le_pow_left₀ (zero_le_one.trans (hw i c).1) (hw i c).2 _))
    ((y v t i).nonneg (fun _ => sq_nonneg _)) (by positivity)

def pool (t : ℕ) : g.Plan :=
  (fair g.S).bind (fun b => (fair g.V).bind (g.exhibit y t b))

theorem eval_pool t f : (g.pool y t).eval f =
    (fair g.S).eval (fun b => (fair g.V).eval (fun u => (g.exhibit y t b u).eval f)) := rfl

private def cell (w : g.Cost) t i v b :=
  (y v t i).eval fun c => g.Q (g.sight y t b (g.through v i b)) i c * w i c

private theorem incur_pool t (w : g.Cost) :
    (g.pool y t).eval (g.incur w) =
      (fair g.V).eval (fun v => ∑ i, (fair g.S).eval (g.cell y w t i v)) := by
  rw [eval_pool]
  simp only [exhibit, incur_joint, FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  conv => rhs; rw [FMeasure.eval_comm]
  refine (fair g.S).congr fun b _ => ?_
  rw [fair_perm _ (g.visit b i).symm]
  refine (fair g.V).congr fun v _ => ?_
  have : g.sight y t b ((g.visit b i).symm v) i = y v t i := by
    unfold sight line; rw [Equiv.apply_symm_apply]
  rw [this]; rfl

private theorem cell_le (h : g.Diagonal y) {t} (ht : t < g.R) (i v)
    (hw : g.Box w) :
    (fair g.S).eval (g.cell y w t i v) ≤
      (y v t i).eval (fun c => g.q t i c * w i c) + g.M/g.R := by
  have := g.error y h ht v i hw
  simp only [offset,err,FMeasure.eval_sub,FProb.eval_const,sub_mul] at this
  unfold cell
  rw [FMeasure.eval_comm]
  simp only [eval_mul_right]
  exact (sub_le_iff_le_add'.mp this)

theorem exposure (h : g.Diagonal y)
    (hw : g.Box w) {B} (hb : ∀ v, g.bill (y v) w ≤ g.R*B) :
    ∑ t ∈ range g.R, (g.pool y t).eval (g.incur w) ≤ g.R*B + g.n*g.M := by
  simp_rw [incur_pool]
  rw [← (fair g.V).eval_sum _ (fun v t => ∑ i, (fair g.S).eval (g.cell y w t i v))]
  refine eval_le _ (fun v => ?_)
  refine (sum_le_sum (fun t ht => sum_le_sum (fun i _ =>
    g.cell_le y h (mem_range.mp ht) i v hw))).trans ?_
  simp only [sum_add_distrib,sum_const,card_range,card_univ,nsmul_eq_mul]
  apply add_le_add (hb v)
  rw [mul_left_comm,mul_div_cancel₀ _ g.Rpos.ne']

end Game
end


-- === EllipticRank/Particle/Scatter.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

private def entry (i : g.I) (c : g.C) (a : g.Row) :=
  if a i = c then g.hit i a else 0

private theorem formula (s : Finset g.C) (P : g.Plan)
    (h : ∀ a ∈ P.supp, ∀ i, a i ∈ s)
    (w : g.Cost) :
    P.eval (g.incur w) =
      ∑ i, ∑ c ∈ s, P.eval (g.entry i c) * w i c := by
  have e : P.eval (g.incur w) =
      P.eval (fun a => ∑ i, ∑ c ∈ s, g.entry i c a * w i c) := by
    refine P.congr fun a ha => sum_congr rfl (fun i _ => ?_)
    simp [entry,h a ha]
  rw [e]
  simp only [FMeasure.eval_sum,eval_mul_right]

variable {K : Type} [Fintype K]

theorem scatter (F : K → g.Row → ℝ)
    (P : g.Plan) (s : Finset g.C)
    (h : ∀ a ∈ P.supp, ∀ i, a i ∈ s) :
    ∃ D : g.Plan,
      D.supp.card ≤ Fintype.card K + g.n*s.card + 1 ∧
      (∀ k, D.eval (F k) = P.eval (F k)) ∧
      ∀ w, D.eval (g.incur w) = P.eval (g.incur w) := by
  obtain ⟨D,sub,num,e⟩ := thin P (fun k : K ⊕ (g.I × s) =>
    k.elim F (fun p => g.entry p.1 p.2))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] at num

  refine ⟨D,num,fun k => e (.inl k),fun w => ?_⟩
  rw [g.formula s D (fun a ha => h a (sub ha)), g.formula s P h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c hc =>
    congrArg (· * w i c) (e (.inr (i,⟨c,hc⟩)))

def keys (y : g.Panel) (t : ℕ) : Finset g.C :=
  univ.biUnion fun vi : g.V × g.I => (y vi.1 t vi.2).supp

theorem keys_pool (y : g.Panel) t :
    ∀ a ∈ (g.pool y t).supp, ∀ i, a i ∈ g.keys y t := by
  refine on_supp _ fun f hf => ?_
  rw [eval_pool, ← (fair g.S).eval_zero]
  refine (fair g.S).congr fun b _ => ?_
  rw [← (fair g.V).eval_zero]
  refine (fair g.V).congr fun u _ => ?_
  rw [← (g.exhibit y t b u).eval_zero]
  exact (g.exhibit y t b u).congr fun a ha => hf a fun i => mem_biUnion.mpr
    ⟨(g.line b u i,i),mem_univ _, supported (g.sight y t b u) i a ha⟩

theorem card_keys {B N} {y : g.Panel} (h : ∀ v, g.Cert B N (y v))
    {t} (ht : t < g.R) :
    (g.keys y t).card ≤ (g.R^6*g.n)*N := by
  unfold n
  rw [← card_V, ← Fintype.card_prod, ← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun vi _ => (h vi.1).1 _ ht vi.2)

omit [Fintype K] in
theorem tested_pool {F : ℕ → K → g.Row → ℝ} {y : g.Panel} (h : g.Tested F y)
    {t} (ht : t < g.R) (k) :
    (g.pool y t).eval (F t k) = (g.dense t).eval (F t k) := by
  rw [eval_pool]
  simp [h t ht]

def rowWidth (d H : ℕ) :=
  d + g.n*(g.R^6*g.n*g.vertexWidth d H) + 1

def docketWidth (d H : ℕ) :=
  g.R^6*g.vertexWidth d H + g.R*g.rowWidth d H

theorem present {B H} (can : g.Can B H) (F : ℕ → K → g.Row → ℝ) :
    ∃ D : ℕ → g.Plan,
      (∀ t, t < g.R → (D t).supp.card ≤ g.rowWidth (Fintype.card K) H) ∧
      (∀ t, t < g.R → ∀ k, (D t).eval (F t k) = (g.dense t).eval (F t k)) ∧
      ∃ d : Finset g.Row,
        d.card ≤ g.docketWidth (Fintype.card K) H ∧
        ∀ w, g.Box w → (∀ a ∈ d, g.Claim w a) →
          (1+g.e) * ∑ t ∈ range g.R, (D t).eval (g.rival w) ≤ g.R*B + g.n*g.M := by
  obtain ⟨y,diag,test,c⟩ := g.panel can F
  choose d sd low using fun v => (c v).2
  choose D size f e using fun t => g.scatter (F t) _ _ (g.keys_pool y t)
  have width t (ht : t < g.R) :
      (D t).supp.card ≤ g.rowWidth (Fintype.card K) H := by
    refine (size t).trans ?_
    unfold rowWidth
    gcongr
    exact g.card_keys c ht
  refine ⟨D,width,fun t ht k => (f t k).trans (g.tested_pool test ht k),
    univ.biUnion d ∪ (range g.R).biUnion (fun t => (D t).supp),?_,?_⟩
  · refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
    · rw [← card_V, ← card_univ]
      exact card_biUnion_le_card_mul _ _ _ (fun v _ => sd v)
    · simpa using card_biUnion_le_card_mul _ _ _ (fun t ht => width t (mem_range.mp ht))
  intro w hw hd
  refine le_trans ?_ (g.exposure y diag hw (fun v =>
    low v w hw fun a ha => hd a
      (mem_union_left _ (mem_biUnion.mpr ⟨v,mem_univ _,ha⟩))))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [← e, ← FMeasure.eval_mul]
  exact (D t).mono_on fun a ha => hd a
    (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,ha⟩))

end Game
end


-- === EllipticRank/Particle/Widths.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

theorem widths (k H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H) :
    let d := g.R * (g.n*k)
    g.docketWidth d H ≤ k*(H*g.R^20) ∧
    1 + g.R*(g.rowWidth d H*g.R) ≤ k*(H*g.R^20) := by
  intro d
  have two := g.ok.two
  have nr : g.n ≤ g.R := g.ok.many
  have r : 1 ≤ g.R := by omega
  have add {a b c : ℕ} (h : a ≤ c) (h' : b ≤ c) : a+b ≤ g.R*c :=
    (Nat.add_le_add h h').trans (by rw [← two_mul]; gcongr)
  have hd : d ≤ g.R^3*k := by
    unfold d
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [show g.R^3 = g.R*g.R^2 by ring]
    gcongr
    exact nr.trans (le_self_pow₀ r (by decide))
  have hc : g.n*g.R^2 ≤ g.R^3*k :=
    calc
      _ ≤ g.R*g.R^2 := by gcongr
      _ = g.R^3 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ hk
  have v : g.vertexWidth d H ≤ g.R^7*(k*H) :=
    calc
      _ ≤ (g.R*(g.R^2*(g.R*(g.R^3*k))))*H :=
        Nat.mul_le_mul_right _ (add (Nat.mul_le_mul_left _ (add hd hc)) (by apply Nat.succ_le_of_lt; positivity))
      _ = _ := by ring

  have row : g.rowWidth d H ≤ g.R^17*(k*H) := by
    unfold rowWidth
    rw [show g.R^17*(k*H) = g.R*(g.R*(g.R^15*(k*H))) by ring]
    refine add (add (hd.trans ?_) ?_) (by apply Nat.succ_le_of_lt; positivity)
    · gcongr
      · decide
      · exact Nat.le_mul_of_pos_right _ hH
    · rw [show g.R^15*(k*H) = g.R*(g.R^6*g.R*(g.R^7*(k*H))) by ring]
      gcongr
  rw [show k*(H*g.R^20) = g.R*(g.R^19*(k*H)) by ring]
  constructor
  · unfold docketWidth
    apply add
    · rw [show g.R^19*(k*H) = g.R^12*(g.R^7*(k*H)) by ring]
      gcongr
      decide
    · rw [show g.R^19*(k*H) = g.R^2*(g.R^17*(k*H)) by ring]
      exact Nat.mul_le_mul (le_self_pow₀ r (by decide)) row
  · refine add (by apply Nat.succ_le_of_lt; positivity) ?_
    rw [show g.R^19*(k*H) = g.R*(g.R^17*(k*H)*g.R) by ring]
    gcongr

end Game
end


-- === EllipticRank/Particle/Round.lean ===
section


open Finset
open scoped Classical

namespace Game

variable (g : Game)

private theorem reduce {z c : ℝ}
    (h : (1+g.e)*c ≤ g.R*(z+1/2) + g.n*g.M) :
    c + g.n*g.M ≤ g.R*(z/(1+g.e)+1/2) := by
  have p : 0 < 1+g.e := by linarith [g.ok.pos]
  have hM := g.Mpos
  apply le_of_mul_le_mul_left _ p
  have e : (1+g.e) * (g.R*(z/(1+g.e)+1/2)) = g.R*(z+1/2)+(g.e*g.R)/2 := by
    field_simp; ring
  rw [e]
  have h' : 16*g.n*g.M ≤ g.e*g.R := g.ok.detail
  linarith [mul_le_mul_of_nonneg_right g.ok.small
    (show 0 ≤ (g.n:ℝ)*g.M by positivity),show 0 ≤ (g.n:ℝ)*g.M by positivity]

theorem step {H z} (hH : 1 ≤ H) (can : g.Can (z+1/2) H) :
    g.Can (z/(1+g.e)+1/2) (H*g.R^20) := by
  intro K _ f
  let L := Fin g.R × (g.I × Option K)
  let f' t i (k : Option K) := k.elim (fun _ => 1) (fun j => f j t i)
  choose F hF using fun x : L => g.due x.1 x.2.1 (f' x.1 x.2.1 x.2.2)
  obtain ⟨D,s,e,d,hd,h⟩ := g.present can (fun t x => F x t)

  have eq t (ht : t < g.R) i k :
      (g.float D t i).eval (f' t i k) = (g.x t i).eval (f' t i k) :=
    hF (⟨t,ht⟩,i,k) D (fun r hr => e r (hr.trans ht) _)
  let y : g.Tape := fun t i =>
    if ht : t < g.R then ⟨g.float D t i, (eq t ht i none).trans ((g.x t i).eval_const 1)⟩
    else g.x t i
  have rel t (ht : t < g.R) i : (y t i).toFMeasure = g.float D t i := by simp [y,ht]

  obtain ⟨wd,ws⟩ := g.widths (Fintype.card K+1) H (by omega) hH
  have size : Fintype.card L = g.R*(g.n*(Fintype.card K + 1)) := by simp [L, n]
  rw [size] at s hd
  refine ⟨y,⟨?_,d,hd.trans wd,fun w hw hh =>
    (g.bill_float rel hw).trans (g.reduce (h w hw hh))⟩, ?_⟩
  · intro t ht i
    rw [rel t ht]
    refine (g.card_float D _ s t ht.le i).trans (le_trans ?_ ws)
    gcongr
  · intro t ht i k
    rw [rel t ht]
    exact eq t ht i (some k)

theorem many_rounds (T : ℕ) :
    g.Can (g.M/(1+g.e)^T+1/2) (g.R^(1+20*T)) := by
  induction T with
  | zero =>
    rw [pow_zero,div_one,Nat.mul_zero,Nat.add_zero,pow_one]
    exact g.can_zero
  | succ T ih =>
    rw [pow_succ (1+_),← div_div]
    rw [Nat.mul_succ,← add_assoc,pow_add]
    exact g.step (Nat.one_le_pow _ _ (by have := g.ok.two; omega)) ih

theorem obstruct (T : ℕ) (h : 2*g.M < (1+g.e)^T) :
    ∃ docket : Finset g.Row, docket.card ≤ g.R^(2+20*T) ∧
      ∀ w, g.Box w → (∀ a ∈ docket, g.Claim w a) → False := by
  have lt : g.M/(1+g.e)^T + 1/2 < 1 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith [g.Mpos])]
    linarith
  obtain ⟨d,size,h⟩ := g.finish (g.many_rounds T) lt
  rw [show 2+20*T = (1+20*T)+1 by omega,pow_succ']
  exact ⟨d,size.trans (Nat.mul_le_mul_right _ g.ok.two),h⟩

end Game
end


end Conjectures.Bsd.OraclePlateProof.Particle

end O04EnergyRound
-- ===== end Conjectures.Bsd.OraclePlateProof.O04EnergyRound =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.O05PicksTree =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Particle/Picks.lean
- OAI/NumberTheory/EllipticRank/Particle/Clock.lean
- OAI/NumberTheory/EllipticRank/Particle/Schedule.lean
- OAI/NumberTheory/EllipticRank/Particle/Response.lean
- OAI/NumberTheory/EllipticRank/Particle/Tree.lean
- OAI/NumberTheory/EllipticRank/Particle/Scroll.lean
-/

noncomputable section O05PicksTree

namespace Conjectures.Bsd.OraclePlateProof.Particle

open Finset
open scoped Classical

-- === EllipticRank/Particle/Picks.lean ===
section


open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}


variable {I C : Type} [Fintype I]
  {R : ℕ} {e M : ℝ}

def compares (e : ℝ) (f g : X) : Cell X where
  zone := {x | x f ≤ (1+e)*x g}
  closed := isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  convex := by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

private theorem split {s : Finset (I × C)} (p : FProb s) :
    ∃ q : I → FMeasure C,
      (∀ i, (q i).supp.card ≤ s.card) ∧
      (∑ i, (q i).mass = 1) ∧
      ∀ w : I → C → ℝ,
        (∑ i, (q i).eval (w i)) = p.eval (fun x => w x.val.1 x.val.2) := by
  let q i := (p.toFMeasure.density
    (fun x => if x.val.1 = i then 1 else 0) (by intros; split <;> norm_num)).map (fun x => x.val.2)
  have e (w : I → C → ℝ) :
      (∑ i, (q i).eval (w i)) = p.eval (fun x => w x.val.1 x.val.2) := by
    unfold q
    simp only [FMeasure.eval_map,FMeasure.eval_density]
    rw [← p.eval_sum univ (fun x i => _)]
    exact p.congr (fun _ _ => by simp)

  refine ⟨q,?_,(e (fun _ _ => 1)).trans (p.eval_const 1),e⟩
  intro i
  have : ∀ c ∈ (q i).supp, c ∈ s.image Prod.snd :=
    on_supp _ fun _ h => by
      unfold q
      rw [FMeasure.eval_map,FMeasure.eval_density, ← p.eval_zero]
      refine p.congr (fun x _ => ?_)
      rw [h _ (mem_image_of_mem _ x.property),mul_zero]
  exact (card_le_card (fun c => this c)).trans card_image_le

variable (key : I → C → X)

private def clip (M : ℝ) (x : Point X) (i : I) (c : C) :=
  max 1 (min M (x (key i c)))

private theorem contest
    (ok : Budget e M (Fintype.card I) R)
    (v : D.Viable L R)
    (box : ∀ i c, D.Ded L (2*R) (fun x => x (key i c) ∈ Set.Icc 1 M))
    (a : I → C)
    (fail_a : ¬ D.Viable (L ∪ Set.range
      (fun k : I × C => compares e (key k.1 (a k.1)) (key k.1 k.2))) R) :
    ∃ q : I → FMeasure C, (∀ i, (q i).supp.card ≤ R) ∧
      (∑ i, (q i).mass = 1) ∧
      D.Ded L (R^5) (fun x =>
        (1+e)*(∑ i, (q i).eval (clip key M x i)) ≤
          ∑ i, (q i).mass * clip key M x i (a i)) := by
  obtain ⟨s,w,fs⟩ := fail fail_a
  let diff : Point X →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun k =>
    LinearMap.proj (key k.val.1 (a k.val.1)) - (1+e) • LinearMap.proj (key k.val.1 k.val.2))
  obtain ⟨p,h⟩ := separate diff
    (continuous_pi (fun _ => (continuous_apply _).sub
      (continuous_const.mul (continuous_apply _)))) v
    (fs.implies fun _ hf hi => hf fun k hk => sub_nonpos.mp (hi ⟨k,hk⟩))
  obtain ⟨q,num,one,ev⟩ := split p
  refine ⟨q,fun i => (num i).trans w,one,?_⟩
  have eq i c : D.Ded L (2*R) (fun x => clip key M x i c = x (key i c)) :=
    (box i c).implies (fun _ hx => by rw [clip,min_eq_right hx.2,max_eq_right hx.1])
  have g := gather (fun k : I × C => (eq k.1 (a k.1)).pair (eq k.1 k.2)) s
  refine (((h.pair g).weaken ?_).implies ?_)
  · calc
      _ ≤ R + R*(2*R+2*R) := by gcongr
      _ ≤ 5*R^2 := by nlinarith [ok.two]
      _ ≤ R^3 * R^2 := by
        gcongr
        exact (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left ok.two _)
      _ = _ := by ring

  · intro x hx
    simp_rw [← FMeasure.eval_const]
    rw [ev,ev (fun i _ => clip key M x i (a i)),← p.eval_mul,← sub_nonneg, ← p.eval_sub]
    refine hx.1.le.trans_eq (p.congr (fun k _ => ?_))
    rw [(hx.2 _ k.property).1,(hx.2 _ k.property).2]
    rfl

theorem picks [Nonempty C] (T : ℕ) (enough : 2*M < (1+e)^T)
    (ok : Budget e M (Fintype.card I) R)
    (v : D.Viable L (R^(7 + 20*T)))
    (box : ∀ i c, D.Ded L (2*R) (fun x => x (key i c) ∈ Set.Icc 1 M)) :
    ∃ a : I → C, D.Viable (L ∪ Set.range
      (fun k : I × C => compares e (key k.1 (a k.1)) (key k.1 k.2))) R := by
  have vr : D.Viable L R :=
    v.weaken (le_self_pow₀ (by have := ok.two; omega) (by omega))
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨isEmptyElim,by rw [Set.range_eq_empty, Set.union_empty]; exact vr⟩
  | inr h =>
    by_contra! no
    choose q s one ded using fun a => contest key ok vr box a (no a)
    let g : Game := { I, C, R, e, M, ok, challenge := q, sparse := s, one }
    obtain ⟨d,small,bad⟩ := g.obstruct T enough
    have w : d.card * R^5 ≤ R^(7+20*T) := by
      refine (Nat.mul_le_mul_right _ (show d.card ≤ R^(2+20*T) from small)).trans ?_
      rw [← pow_add,show 2+20*T+5 = 7+20*T by omega]
    obtain ⟨x,hx⟩ := v.witness (gather ded d) w
    exact bad (clip key M x) (fun _ _ =>
      ⟨le_max_left ..,max_le ok.one (min_le_left ..)⟩) hx

end Desk
end


-- === EllipticRank/Particle/Clock.lean ===
section


open Finset
open scoped Classical

structure Clock where
  e : ℝ
  M : ℝ
  T : ℕ
  N : ℕ
  r : ℕ

def Clock.OK (c : Clock) : Prop :=
  Budget c.e c.M c.N c.r ∧ 3 ≤ c.r ∧ 2*c.M < (1+c.e)^c.T

def Clock.span (c : Clock) (n : ℕ) :=
  c.r ^ ((9 + 20*c.T)^n)

namespace Clock.OK
variable {c : Clock}

theorem span_mono (ok : c.OK) : Monotone c.span := by
  have := ok.2.1
  intro n m h
  unfold span
  gcongr

theorem room (ok : c.OK) (n : ℕ) : c.r ≤ c.span n := by
  simpa [span] using ok.span_mono (Nat.zero_le n)

theorem budget (ok : c.OK) {k} (h : k ≤ c.N) (n : ℕ) :
    Budget c.e c.M k (c.span n) := by
  have b := ok.1
  refine ⟨b.pos,b.small,b.one,b.two.trans (ok.room n),
    h.trans (b.many.trans (ok.room n)),?_⟩
  refine le_trans ?_ (le_trans b.detail ?_)
  · have : 0 ≤ c.M := zero_le_one.trans b.one
    gcongr
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ok.room n)) b.pos.le

theorem split (ok : c.OK) {k} (h : k ≤ c.N) (n : ℕ) :
    (k+1)*(c.span n)^(7+20*c.T) ≤ c.span (n+1) := by
  have b := ok.budget h n
  have sq : k+1 ≤ (c.span n)^2 := by nlinarith [b.many,b.two]
  refine (Nat.mul_le_mul_right _ sq).trans_eq ?_
  rw [← pow_add]
  unfold span
  rw [← pow_mul,pow_succ (9+20*c.T) n, ← add_assoc]

end Clock.OK
end


-- === EllipticRank/Particle/Schedule.lean ===
section


open Finset
open scoped Classical

open Real

def schedule (p : ℝ) (n : ℕ) : Clock where
  e := 1/p^2
  M := exp p
  T := ⌈8*p^3⌉₊
  N := n*n
  r := n^6

variable {p : ℝ} {n : ℕ}

private theorem days (hp : 2 ≤ p) :
    2*exp p < (1 + 1/p^2)^⌈8*p^3⌉₊ := by
  have p0 : 0 < p := by linarith
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (by positivity) (by positivity),log_exp]
  have ll : 1/(2*p^2) ≤ log (1+1/p^2) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    nlinarith
  calc
    log 2 + p < 4*p := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    _ = 8*p^3*(1/(2*p^2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) ll (by positivity) (by positivity)

theorem schedule_ok (hp : 2 ≤ p) (hn : 16 ≤ n) (hm : exp p ≤ n) : (schedule p n).OK := by
  have p0 : 0 < p := by linarith
  have pn : p ≤ n := by linarith [add_one_le_exp p]
  have sp : 3 ≤ n^6 := (by omega : 3 ≤ n).trans (Nat.le_self_pow (by decide) _)
  refine ⟨?_,sp,days hp⟩
  simp only [schedule]

  refine ⟨by positivity,by rw [div_le_iff₀ (by positivity)]; nlinarith,
    one_le_exp p0.le,by omega,?_,?_⟩
  · rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  · push_cast
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ (n:ℝ)^2 * ((n:ℝ)*((n:ℝ)*n)*(n:ℝ)) := by
        have : (16:ℝ) ≤ n := by exact_mod_cast hn
        gcongr
      _ = _ := by ring

private theorem factor (hp : 2 ≤ p) :
    (9:ℝ) + 20*⌈8*p^3⌉₊ ≤ p^11 := by
  have p0 : 0 < p := by linarith
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*p^3)
  have h3 : 1 ≤ p^3 := one_le_pow₀ (by linarith)
  calc
    _ ≤ 2^8*p^3 := by linarith
    _ ≤ p^8*p^3 := by gcongr
    _ = _ := by rw [←pow_add]

variable {k : ℕ} {t l : ℝ}

private theorem c_factor (ht : 1 ≤ t) (slow : 1000*k*t ≤ l) :
    (6*((9:ℝ) + 20*⌈8*(exp t)^3⌉₊)^(k+k) + 1)*k ≤ exp (l/16) := by
  have p2 : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have kt : (k:ℝ) ≤ k*t := le_mul_of_one_le_right (by positivity) ht
  have e : 1 ≤ exp (22*k*t) := one_le_exp (by positivity)
  have a : ((9:ℝ) + 20*⌈8*(exp t)^3⌉₊)^(k+k) ≤ exp (22*k*t) := by
    refine (pow_le_pow_left₀ (by positivity) (factor p2) _).trans_eq ?_
    rw [←pow_mul,←exp_nat_mul]; push_cast; ring_nf
  calc
    _ ≤ (7 * exp (22*k*t)) * k := by gcongr; linarith
    _ = exp (22*k*t) * (7*k) := by ring
    _ ≤ exp (22*k*t) * exp (7*k) := by gcongr; linarith [add_one_le_exp (7*(k:ℝ))]
    _ ≤ _ := by rw [←exp_add,exp_le_exp]; linarith

private theorem mass (ht : 1 ≤ t) (slow : 1000*k*t ≤ l)
    (hn : (n:ℝ) = exp (exp l)^k) :
    ((schedule (exp t) n).span (k+k) : ℝ)*n ≤ exp (exp (17/16*l)) := by
  simp only [Clock.span,schedule,Nat.cast_pow]
  rw [hn,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]
  push_cast
  calc
    _ ≤ exp (l/16) * exp l := le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (c_factor ht slow) (exp_pos l).le)
    _ = _ := by rw [←exp_add]; ring_nf

private theorem core (hk : 1 ≤ k) (ht : 1 ≤ t) (slow : 1000*k*t ≤ l)
    (hn : (n:ℝ) = exp (exp l)^k) :
    (schedule (max 2 (exp t)) n).OK ∧
    ((schedule (max 2 (exp t)) n).span (k+k) : ℝ)*n ≤ exp (exp (17/16*l)) := by
  have hp : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have kr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have lge : 1000*t ≤ l := le_trans (by gcongr; linarith) slow
  have H : exp (exp l) ≤ n := by
    rw [hn]
    exact le_self_pow₀ (one_le_exp (exp_pos _).le) (by omega)
  rw [max_eq_right hp]
  refine ⟨schedule_ok hp ?_ ?_,mass ht slow hn⟩
  · have : (16:ℝ) ≤ n := by linarith [add_one_le_exp l,add_one_le_exp (exp l)]
    exact_mod_cast this
  · refine le_trans ?_ H
    rw [exp_le_exp,exp_le_exp]
    linarith

theorem scheduled (hk : 1 ≤ k) (H : ℕ)
    (h : ⌈exp (exp (exp (exp (1000*(k:ℝ)))))⌉₊ ≤ H) :
    let l := log (log H)
    let u := log (log l)
    let p := max 2 (exp (l/u))
    let n := H^k
    (schedule p n).OK ∧ ((schedule p n).span (k+k) : ℝ)*n ≤ exp (exp (17/16*l)) := by
  intro l u p n
  have down {x y : ℝ} (h : exp x ≤ y) : x ≤ log y ∧ exp (log y) = y :=
    ⟨by simpa using log_le_log (exp_pos _) h, exp_log ((exp_pos _).trans_le h)⟩
  obtain ⟨a,e⟩ := down (Nat.ceil_le.mp h)
  obtain ⟨b,f⟩ := down a
  change _ ≤ l at b
  change exp l = _ at f
  obtain ⟨c,g⟩ := down b
  obtain ⟨d,i⟩ := down c
  change _ ≤ u at d
  change exp u = _ at i
  have ul : u ≤ l := by linarith [add_one_le_exp u,add_one_le_exp (log l)]
  have pos : 0 < u := lt_of_lt_of_le (by positivity) d
  refine core hk ((one_le_div pos).mpr ul) ?_ ?_
  · rw [←mul_div_assoc,div_le_iff₀ pos,mul_comm l]
    exact mul_le_mul_of_nonneg_right d (pos.le.trans ul)
  · unfold n
    rw [f,e,Nat.cast_pow]

end


-- === EllipticRank/Particle/Response.lean ===
section


open Finset
open scoped Classical

abbrev Query (X : Type) := Finset X × Finset (X → Prop)

def Query.Below {X : Type} (q : Query X) (n : ℕ) :=
  q.1.card ≤ n ∧ q.2.card ≤ n

namespace Desk
variable {X : Type}

def Answer (D : Desk X) (c : Clock) (L : Ledger X) (m : X → Prop) :=
  ∃ a, m a ∧ ∀ f, m f → D.Ded L 1 (fun x => x a ≤ (1+c.e)*x f)

def Break (D : Desk X) (c : Clock) (L : Ledger X) (m : X → Prop) :=
  ∃ f, m f ∧ D.Ded L 1 (fun x => ¬(1 < x f ∧ x f < c.M))

def Response (D : Desk X) (c : Clock) (Base L : Ledger X) (n : ℕ)
    (q : Query X) :=
  ∃ v : Point X, D.Pins L q.1 v ∧
    ∀ m ∈ q.2, (∃ f, m f) →
      D.Answer c L m ∨
      ∃ B, Base ⊆ B ∧ D.Viable B (c.span n) ∧
        D.Pins B q.1 v ∧ D.Break c B m

variable {D : Desk X} {Base L M : Ledger X} {c : Clock} {n : ℕ}

theorem Pins.lift {s t : Finset X} {v}
    (h : D.Pins L s v) (l : L ⊆ M) (st : t ⊆ s) :
    D.Pins M t v :=
  (h.mono l).implies fun _ e f g => e f (st g)

theorem Response.lift {q r : Query X} {k}
    (h : D.Response c Base L n q) (ok : c.OK) (l : L ⊆ M) (kn : k ≤ n) (sub : r ≤ q) :
    D.Response c Base M k r :=
  let ⟨_,p,g⟩ := h
  ⟨_,p.lift l sub.1,fun m hm em => (g m (sub.2 hm) em).imp
    (fun ⟨_,a,h⟩ => ⟨_,a,fun f hf => (h f hf).mono l⟩)
    (fun ⟨_,b,v,p,h⟩ => ⟨_,b,v.weaken (ok.span_mono kn),p.lift (by rfl) sub.1,h⟩)⟩

private theorem safe {m : X → Prop}
    (h : ¬∃ B, L ⊆ B ∧ D.Viable B (c.span n) ∧ D.Break c B m)
    (f) (hf : m f) :
    D.Ded L (2*c.span n) (fun x => x f ∈ Set.Icc 1 c.M) := by
  have ded (u : Cell X) (bad : ∀ x ∈ u.zone, ¬(1 < x f ∧ x f < c.M)) :
      D.Ded L (c.span n) (fun x => x ∉ u.zone) :=
    fail_one fun v => h ⟨_,Set.subset_insert _ _,v,f,hf,
      (ax (Set.mem_insert u L)).implies bad⟩

  let lo : Cell X := ⟨{x | x f ≤ 1}, isClosed_le (continuous_apply _) continuous_const,
    (convex_Iic 1).linear_preimage (LinearMap.proj f : Point X →ₗ[ℝ] ℝ)⟩
  let hi : Cell X := ⟨{x | c.M ≤ x f}, isClosed_le continuous_const (continuous_apply _),
    (convex_Ici c.M).linear_preimage (LinearMap.proj f : Point X →ₗ[ℝ] ℝ)⟩
  rw [two_mul]
  exact ((ded lo (fun _ le e => e.1.not_ge le)).pair
    (ded hi (fun _ le e => e.2.not_ge le))).implies fun _ q =>
      ⟨le_of_not_ge q.1,le_of_not_ge q.2⟩

theorem respond [Nonempty X] (ok : c.OK) (b : Base ⊆ L)
    (v : D.Viable L (c.span (n+1)))
    {q : Query X} (hq : q.Below c.N) :
    ∃ Z, L ⊆ Z ∧ D.Viable Z (c.span n) ∧ D.Response c Base Z n q := by
  obtain ⟨M,l,v,z,p⟩ := pin (s := q.1) (v.weaken (ok.split hq.1 n))
  let bad m := ∃ B, M ⊆ B ∧ D.Viable B (c.span n) ∧ D.Break c B m
  let tasks := q.2.filter (fun m => (∃ f, m f) ∧ ¬ bad m)
  have good (i : tasks) := (mem_filter.mp i.property).2
  let key (i : tasks) (f : X) : X := if i.val f then f else (good i).1.choose
  have valid (i : tasks) f : i.val (key i f) := by
    unfold key; split
    · assumption
    · exact (good i).1.choose_spec

  have num : Fintype.card tasks ≤ c.N := by
    rw [Fintype.card_coe]
    exact (card_filter_le ..).trans hq.2
  obtain ⟨a,v⟩ := picks key c.T ok.2.2 (ok.budget num n) v
    (fun i f => safe (good i).2 _ (valid i f))
  refine ⟨_,l.trans Set.subset_union_left,v,z,p.lift Set.subset_union_left (by rfl),?_⟩
  intro m hm em
  by_cases h : bad m
  · obtain ⟨B,k,t,br⟩ := h
    exact .inr ⟨B,(b.trans l).trans k,t,p.lift k (by rfl),br⟩
  left
  let i : tasks := ⟨m,mem_filter.mpr ⟨hm,em,h⟩⟩
  refine ⟨_, valid i (a i),fun f hf => ?_⟩
  have e : key i f = f := ite_eq_left hf
  rw [← e]
  exact ax (c := compares c.e (key i (a i)) (key i f)) (.inr ⟨(i,f),rfl⟩)

end Desk
end


-- === EllipticRank/Particle/Tree.lean ===
section


open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

theorem tree [Nonempty X] {c : Clock} (ok : c.OK)
    {Base : Ledger X} (b : Base ⊆ L)
    (reserve k : ℕ) (v : D.Viable L (c.span (reserve+k))) :
    ∃ f : List (Query X) → Ledger X,
      (∀ l, L ⊆ f l) ∧
      (∀ a b, a <+: b → f a ⊆ f b) ∧
      ∀ l, l.length ≤ k →
        D.Viable (f l) 3 ∧
        ∀ q ∈ l, q.Below c.N → D.Response c Base (f l) reserve q := by
  induction k generalizing L with
  | zero =>
    refine ⟨fun _ => L,by simp,by simp,?_⟩
    simp only [nonpos_iff_eq_zero, List.length_eq_zero_iff]
    rintro _ rfl
    exact ⟨v.weaken (ok.2.1.trans (ok.room _)),by simp⟩
  | succ k ih =>
    have step (q : Query X) :
        ∃ Z, L ⊆ Z ∧ D.Viable Z (c.span (reserve+k)) ∧
          (q.Below c.N → D.Response c Base Z (reserve+k) q) := by
      by_cases h : q.Below c.N
      · obtain ⟨_,l,g,r⟩ := respond (n := reserve+k) ok b v h
        exact ⟨_,l,g,fun _ => r⟩
      exact ⟨_,by rfl,v.weaken (ok.span_mono (by omega)), fun e => (h e).elim⟩
    choose Z s vi r using step
    choose f g m h using fun q => ih (b.trans (s q)) (vi q)

    let F : List (Query X) → Ledger X
      | [] => L
      | q :: l => f q l
    have low : ∀ l, L ⊆ F l
      | [] => by simp [F]
      | q :: l => (s q).trans (g q l)
    refine ⟨F,low,?_,?_⟩
    · rintro (_|⟨q,l⟩) _ ⟨w,rfl⟩
      · exact low _
      · exact m q l (l ++ w) ⟨w,rfl⟩
    · rintro (_|⟨q,l⟩) len
      · exact ⟨v.weaken (ok.2.1.trans (ok.room _)),by simp⟩
      · obtain ⟨vx,rs⟩ := h q l (Nat.le_of_succ_le_succ len)
        refine ⟨vx,fun j hj e => ?_⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (r j e).lift ok (g j l) (Nat.le_add_right _ _) le_rfl
        · exact rs j hj e

end Desk
end

end Conjectures.Bsd.OraclePlateProof.Particle

end O05PicksTree
-- ===== end Conjectures.Bsd.OraclePlateProof.O05PicksTree =====
