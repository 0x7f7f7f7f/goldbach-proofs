import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.AirV4

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

open MeasureTheory

def heavier (q : Strip) (t : ℝ) (ht : 0 < t) : Strip :=
  { q with m := t * q.m, weight := mul_pos ht q.weight }

section Scale

variable (q q' : Strip) (t : ℝ) (ht : 0 < t)

theorem heavier_mass : (heavier q t ht).mass = t * q.mass := by
  unfold Strip.mass Strip.f
  simp only [Strip.band, heavier, mul_assoc, integral_const_mul]

theorem heavier_moment (a : ℝ) : (heavier q t ht).moment a = t * q.moment a := by
  unfold Strip.moment Strip.f Strip.bankAt
  simp only [Strip.band, heavier, mul_assoc, integral_const_mul]

theorem heavier_cost (d : Recipe) : (heavier q t ht).cost d =
    t ^ 2 * (d.N * q.diag d) + t * q.lin d + d.fee := by
  unfold Strip.cost Strip.diag Strip.lin Strip.taxLog Strip.tail
  simp only [heavier]
  ring

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

theorem heavier_reward (d d' : Recipe) (he : d'.η = d.η)
    (R : Tracks S θ) (χ : Color) (a : PPIdx) :
    (heavier q t ht).reward (heavier q' t ht) d' R χ a = t^2 * q.reward q' d R χ a := by
  have pay (b x y u v : ℝ) :
      (heavier q t ht).pay (heavier q' t ht) d' b x y u v =
      t^2 * q.pay q' d b x y u v := by
    unfold Strip.pay Strip.f Strip.bankAt Strip.clipAt
    simp only [heavier, he]
    ring
  unfold Strip.reward
  simp_rw [pay, integral_const_mul]
  rw [mul_left_comm (weight a) (t^2)]
  rfl

end Scale

section Restrict
variable {I E : Type} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
  (L : Layout I E) (R : Tracks S θ) (χ : Color)

def item (a : E) :=
  (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q

def kept (P : I → Prop) (a : E) : Prop :=
  P (L.step a).low.1 ∧ P (L.step a).high.1 ∧ 0 ≤ item L R χ a

def proj (P : I → Prop) (i : Subtype P × Bool) : I × Bool := (i.1.val, i.2)

theorem proj_inj (P : I → Prop) : Function.Injective (proj P) := by
  intro x y e
  have ex : x.1.val = y.1.val := congrArg (fun z : I × Bool => z.1) e
  have ey : x.2 = y.2 := congrArg (fun z : I × Bool => z.2) e
  exact Prod.ext (Subtype.ext ex) ey

variable (P : I → Prop) (t : ℝ) (ht : 0 < t) (d' : Recipe)

def restrictLayout : Layout (Subtype P) (Subtype (kept L R χ P)) where
  d := d'
  ret := L.ret
  slot i := heavier (L.slot (proj P i)) t ht
  step a :=
    let s := L.step a.1
    ⟨s.q, (⟨s.low.1, a.2.1⟩, s.low.2), (⟨s.high.1, a.2.2.1⟩, s.high.2)⟩

theorem restrict_legal (hr : d'.rank = L.d.rank) (h : L.Legal S) :
    (restrictLayout L R χ P t ht d').Legal S where
  prime := h.prime
  pairs i := by
    have a := h.pairs i.val
    refine ⟨a.x, a.ℓ, ?_, a.C, a.b, a.σ⟩
    change t * (L.slot (i.val, true)).m = t * (L.slot (i.val, false)).m * _
    rw [a.m, mul_assoc]
    rfl
  rank hd := by
    obtain ⟨z, s⟩ := h.rank (hr.symm.trans hd)
    exact ⟨z, fun i => s (proj P i)⟩
  separate i j x hi hj := proj_inj P (h.separate (proj P i) (proj P j) x hi hj)
  span i j := h.span i.val j.val
  edges a := h.edges a.val
  injective := by
    intro a b e
    let drop : Step (Subtype P × Bool) → Step (I × Bool) :=
      fun x => ⟨x.q, proj P x.low, proj P x.high⟩
    exact Subtype.ext (h.injective (congrArg drop e))
  route a b eq := by
    obtain ⟨ne, he⟩ := h.route a.val b.val eq
    exact ⟨fun e => ne (congrArg (proj P) e),
      fun e => he (e.imp (congrArg (proj P)) (congrArg (proj P)))⟩

variable [Fintype I] [Fintype E] [DecidablePred P] [DecidablePred (kept L R χ P)]

theorem sum_on {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] (v : A → ℝ) :
    (∑ i : Subtype p, v i.val) = ∑ i : A, if p i then v i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) v).symm

def block (g : Strip → ℝ) (i : I) := ∑ b : Bool, g (L.slot (i,b))

theorem split_sum (g : Strip → ℝ) :
    (∑ i, block L g i) = ∑ i : I × Bool, g (L.slot i) :=
  (Fintype.sum_prod_type (fun j : I × Bool => g (L.slot j))).symm

omit [Fintype E] [DecidablePred (kept L R χ P)] in
theorem restrict_sum (g g' : Strip → ℝ)
    (eq : ∀ q, g (heavier q t ht) = g' q) :
    (∑ i, g ((restrictLayout L R χ P t ht d').slot i)) =
      ∑ i : I, if P i then block L g' i else 0 := by
  rw [Fintype.sum_prod_type, ← sum_on]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun b _ => eq (L.slot (i.val, b))

theorem restrict_moment (a : ℝ) :
    (restrictLayout L R χ P t ht d').moment a =
      ∑ i : I, if P i then t * block L (fun q => q.moment a) i else 0 := by
  unfold Layout.moment
  rw [restrict_sum L R χ P t ht d' (fun q => q.moment a)
    (fun q => t * q.moment a) (fun q => heavier_moment q t ht a)]
  simp only [block, Finset.mul_sum]

theorem restrict_mass :
    (restrictLayout L R χ P t ht d').mass =
      ∑ i : I, if P i then t * block L Strip.mass i else 0 := by
  unfold Layout.mass
  rw [restrict_sum L R χ P t ht d' Strip.mass
    (fun q => t * q.mass) (fun q => heavier_mass q t ht)]
  simp only [block, Finset.mul_sum]

def expense (d : Recipe) (u : ℝ) (q : Strip) :=
  u ^ 2 * (d.N * q.diag d) + u * q.lin d + d.fee

theorem restrict_cost :
    (restrictLayout L R χ P t ht d').cost =
      ∑ i : I, if P i then block L (expense d' t) i else 0 :=
  restrict_sum L R χ P t ht d' (fun q => q.cost d') (expense d' t)
    (fun q => heavier_cost q t ht d')

omit [Fintype I] [DecidablePred P] in
theorem restrict_reward (he : d'.η = L.d.η) :
    (restrictLayout L R χ P t ht d').reward R χ =
      ∑ a : E, if kept L R χ P a then t ^ 2 * item L R χ a else 0 := by
  rw [← sum_on]
  exact Finset.sum_congr rfl fun a _ =>
    heavier_reward (L.slot (L.step a.val).low) (L.slot (L.step a.val).high)
      t ht _ d' he R χ _

end Restrict

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
