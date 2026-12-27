import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LocalWave
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.GraphTransfer

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from GraphTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


namespace NineCM.Budget
export Cubic81.Budget (single single_cost)
end NineCM.Budget

section

/-!
The residue quadratic form with a separate bound for each edge.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net.Packing

open Twist Balance

variable {X H : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (S : Finset X) (u : H → X)

lemma term_bound (b z w : ℂ) : |term b z w| ≤ ‖b‖ * ((‖z‖^2 + ‖w‖^2)/2) := by
  refine (pair_bound (b*z) w).trans ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖z‖-‖w‖)]) (norm_nonneg _)

omit [DecidableEq H] in
theorem form_bound (b : H → ℂ) (v : X → ℂ) :
    -form S u b v ≤ ∑ i ∈ posts S u, share i * (‖b i.1.2‖ * ‖v (owner u i)‖^2) := by
  rw [as_edges,← sum_neg_distrib,posts,sum_product]
  refine sum_le_sum fun e _ => ?_
  rw [Fintype.sum_bool,← mul_neg]
  simp only [share,owner,endAt,ite_true,Bool.false_eq_true,ite_false]
  have h := (neg_le_abs (weight b v u e)).trans
    (term_bound (b e.2) (v e.1) (v (e.1+u e.2)))
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))

def price (a : ℝ) (i : Post X H) : ℝ := (1+a)*share i

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] in
lemma price_nonneg {a : ℝ} (ha : 0 ≤ a) (i : Post X H) :
    0 ≤ price a i := mul_nonneg (by linarith) (share_nonneg i)

omit [DecidableEq H] in
theorem sum_prices (a : ℝ) : (∑ i ∈ posts S u, price a i) = (1+a)*degree S u := by
  simp only [price,← mul_sum,sum_shares]

end NineCM.Net.Packing

end
end

section

/-!
Capped costs and high-frequency charges in the full dual group.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net.Packing

open Twist Budget Balance Cell

variable {X H : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (S : Finset X) (u : H → X)

def cap (a : ℝ) (h : H) (b : H → ℂ) : ℝ := min 1 ((1+2*a)*‖b h‖)
def ticket (a δ : ℝ) (i : Post X H) (b : H → ℂ) : ℝ := gate δ b * cap a i.1.2 b

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] [Fintype H] in
lemma cap_nonneg {a : ℝ} (ha : 0 ≤ a) (h : H) (b : H → ℂ) : 0 ≤ cap a h b :=
  le_min zero_le_one (by positivity)

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] in
lemma ticket_le {a : ℝ} (ha : 0 ≤ a) (δ : ℝ) (i : Post X H) (b : H → ℂ) :
    ticket a δ i b ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (gate_le _ _) (cap_nonneg ha i.1.2 b)).trans ?_
  rw [one_mul]
  exact min_le_left _ _

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] [Fintype H] in
lemma cap_bound {a : ℝ} (ha : 0 ≤ a) (h : H) (b : H → ℂ) (hle : ‖b h‖ ≤ 1+a) :
    ‖b h‖ ≤ (1+a) * cap a h b := by
  have hn : 0 ≤ (1+2*a)*‖b h‖ := by positivity
  unfold cap
  rcases le_total 1 ((1+2*a)*‖b h‖) with he|he
  · rwa [min_eq_left he, mul_one]
  · rw [min_eq_right he]
    linarith only [mul_nonneg ha hn, mul_nonneg ha (norm_nonneg (b h))]

omit [DecidableEq H] in
theorem discounted {a : ℝ} (ha : 0 ≤ a) (δ : ℝ) (b : H → ℂ) (v : X → ℂ)
    (hc : ∀ h, ‖b h‖ ≤ 1+a) :
    -(∑ i ∈ posts S u, price a i * (ticket a δ i b * ‖v (owner u i)‖ ^ 2)) ≤
      gate δ b * form S u b v := by
  rw [neg_le, ← mul_neg]
  refine (mul_le_mul_of_nonneg_left (form_bound S u b v) (gate_nonneg _ _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := cap_bound ha i.1.2 b (hc _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v (owner u i)‖)) (share_nonneg i))
    (gate_nonneg δ b)).trans (le_of_eq ?_)
  rw [ticket,price]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype X]

omit [DecidableEq H] in
theorem restricted (π : G →+ X) (δ : ℝ) (b : D G → H → ℂ) (m : D G → ℝ)
    (f : D G → ℂ) (v : D G → X → ℂ)
    (hm : ∀ ξ η, m (turn π ξ η) = 𝔼 h, (b ξ h * η (u h)).re)
    (ht : ∀ ξ η, gate δ (b (turn π ξ η)) = gate δ (b ξ))
    (hf : ∀ ξ η, f (turn π ξ η) = expansion S (v ξ) η)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ ξ h, ‖b ξ h‖ ≤ 1+a) :
    -(∑ i ∈ posts S u, price a i *
      charge (fun ξ => ticket a δ i (b ξ)) (fun ξ => v ξ (owner u i))) ≤
        charge ((fun ξ => gate δ (b ξ))*m) f := by
  rw [orbit π S u b m (fun ξ => gate δ (b ξ)) f v hm ht hf]
  simp only [charge, mul_expect, ← expect_sum_comm, ← expect_neg_distrib]
  exact expect_le_expect fun ξ _ => discounted S u ha δ (b ξ) (v ξ) (hc ξ)

end NineCM.Net.Packing

end
end

section

/-!
The finite data used to assemble all three frequency ranges.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net

open Edge Twist Cell Balance

structure Trial (X H : Type*) [AddCommGroup X] (N : ℕ) where
  P : Finset Triple
  J : Finset Triple
  U : Finset Triple
  z : Triple
  c : ℝ
  label : Triple → H
  π : Grid N →+ X

variable {X H : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {N : ℕ} [NeZero N] {S : Finset X} {u : H → X}

namespace Trial

variable (s : Trial X H N)

def r := s.π.comp (reduce N)
def a (δ : ℝ) (ξ : Freq N) := gate δ (adjusted s.z s.label s.U ξ)
def m : Freq N → ℝ := symbol s.z s.U
def f : Freq N → ℂ := wave s.P
def j (ξ : Freq N) : ℂ := s.c * wave s.J ξ
def FX (x : X) (ξ : Freq N) := slice s.r s.P ξ x
def JX (x : X) (ξ : Freq N) : ℂ := s.c * slice s.r s.J ξ x
def b : Freq N → H → ℂ := adjusted s.z s.label s.U

structure Valid (S : Finset X) (u : H → X) : Prop where
  p : ∀ y ∈ s.P, s.π (reduce N y) ∈ S
  j : ∀ y ∈ s.J, s.π (reduce N y) ∈ S
  step : ∀ y ∈ s.U, s.π (reduce N (prod y s.z)) = u (s.label y)

theorem j_split [Fintype X] {s : Trial X H N} (hs : s.Valid S u) (δ : ℝ) :
    charge (1-s.a δ) s.j = ∑ x ∈ S, charge (1-s.a δ) (s.JX x) := by
  refine disjoint s.π S (1-s.a δ) ?_ s.j (fun ξ x => s.JX x ξ) ?_
  · intro ξ η
    simp only [Pi.sub_apply,Pi.one_apply,a,gate_turn s.π s.z s.label δ s.U u hs.step]
  · intro ξ η
    rw [j,wave_turn s.π S s.J hs.j]
    simp only [expansion,mul_sum,JX,r]
    exact sum_congr rfl fun x _ => by ring

end Trial

namespace Packing

variable {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    [Fintype X] {u : H → X} {s : Trial X H N}

def atPost (a δ : ℝ) (s : Trial X H N) (i : Post X H) (ξ : Freq N) : ℝ :=
  ticket a δ i (s.b ξ)

theorem remainder (hs : s.Valid S u) {a : ℝ} (ha : 0 ≤ a) (δ : ℝ)
    (hc : ∀ ξ h, ‖s.b ξ h‖ ≤ 1+a) :
    -(∑ i ∈ posts S u, price a i * charge (atPost a δ s i)
      (s.FX (owner u i)-s.JX (owner u i))) ≤ charge (s.a δ * s.m) (s.f-s.j) := by
  exact restricted S u s.π δ s.b s.m (s.f-s.j)
    (fun ξ x => s.FX x ξ - s.JX x ξ)
    (symbol_turn s.π s.z s.label s.U u hs.step)
    (gate_turn s.π s.z s.label δ s.U u hs.step)
    (wave_remainder s.π S s.P s.J hs.p hs.j s.c) ha hc

theorem positive (hs : s.Valid S u) {a δ σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (ha : 0 < a) (hp : 0 < degree S u)
    (hc : ∀ ξ h, ‖s.b ξ h‖ ≤ 1+a)
    (hlo : -a*(degree S u*C) ≤ charge ((1-s.a δ)*s.m) s.f)
    (hh : (1-a)*(degree S u*C) ≤ main s.m s.f s.j)
    (hf : σ * energy s.f ≤ a*(degree S u*C))
    (hj : (1+σ⁻¹) * charge (1-s.a δ) s.j ≤ a*(degree S u*C))
    (hQ : ∀ i ∈ posts S u, charge (atPost a δ s i) (s.FX (owner u i)) ≤ (2-90*a)*C)
    (hJ : ∀ x ∈ S, energy (s.JX x) ≤ (1+a)*C)
    (hX : ∀ x ∈ S, (1-a)*C ≤ mixed (s.FX x) (s.JX x))
    (hF : ∀ x ∈ S, σ * energy (s.FX x) ≤ a*C)
    (hB : ∀ i ∈ posts S u, σ⁻¹ * miss (atPost a δ s i) (s.JX (owner u i)) ≤ a*C) :
    0 < score N s.P s.U s.z :=
  combine (s.a δ) s.m s.f s.j (posts S u) (price a) (atPost a δ s)
    (fun i => s.FX (owner u i)) (fun i => s.JX (owner u i))
    (symbol_bound s.z s.U) (fun _ => gate_nonneg _ _) (fun _ => gate_le _ _) hσ
    (fun i _ => price_nonneg ha.le i) (fun i _ _ => ticket_le ha.le δ i _)
    (remainder hs ha.le δ hc) hC ha (sum_prices S u a) hp hlo hh hf hj hQ
    (fun _ hi => hJ _ (owner_mem hi)) (fun _ hi => hX _ (owner_mem hi))
    (fun _ hi => hF _ (owner_mem hi)) hB

end Packing
end NineCM.Net

end
end
