import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Card

section
open Finset
open scoped Classical

namespace RoughParity.Packing

theorem matching {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (he : a+b=c+d ∨ a+c=b+d ∨ a+d=b+c) :
    a+d=b+c ∧ b-a=d-c ∧ c-a=d-b := by omega

theorem greedy {r u v z : ℕ} (hu : u ≤ r) (hv : v ≤ 2*r)
    (hz : 9*r < z) : 3*(u+v) < z := by omega

theorem pair_bound {p q d r : ℕ} (hp : p ≤ 2) (hq : 9*r+3 < q)
    (hd : q ≤ 1+p+d) : 9*r < d := by omega

theorem radius {r f : ℕ} (hf : r*(2*r+1) < 6*(r+1)*(f+1)) :
    r+1 < 3*(f+2) := by
  by_contra! hc
  nlinarith [Nat.mul_le_mul_left (2*(r+1)) hc]

theorem dot_bound {ι : Type*} (t : Finset ι) (a b : ι → ℕ) (i j : ℕ)
    (ha : ∀ l ∈ t, a l ≤ 1) (hb : ∀ l ∈ t, b l ≤ 1)
    (hi : ∑ l ∈ t, a l ≤ i) (hj : ∑ l ∈ t, b l ≤ j) :
    ∑ l ∈ t, a l*b l ≤ min i j := by
  refine le_min (le_trans ?_ hi) (le_trans ?_ hj)
  · exact sum_le_sum fun l hl => by simpa using Nat.mul_le_mul_left (a l) (hb l hl)
  · exact sum_le_sum fun l hl => by simpa using Nat.mul_le_mul_right (b l) (ha l hl)

theorem expand {ι : Type*} (t : Finset ι) (m : ℕ) (a : ℕ → ι → ℕ) :
    (∑ l ∈ t, (∑ i ∈ range m, a i l)^2) =
    ∑ i ∈ range m, ∑ j ∈ range m, ∑ l ∈ t, a i l * a j l := by
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => Nat.mul_comm _ _

theorem grid (m : ℕ) :
    6*(∑ i ∈ range m, ∑ j ∈ range m, min i j) + 3*m^2 = 2*m^3+m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : (∑ i ∈ range m, min i m) = ∑ i ∈ range m, i :=
      sum_congr rfl fun i hi => min_eq_left (mem_range.mp hi).le
    have hb : (∑ i ∈ range m, min m i) = ∑ i ∈ range m, i :=
      sum_congr rfl fun i hi => min_eq_right (mem_range.mp hi).le
    have hc : 2*(∑ i ∈ range m, i) + m = m^2 := by
      clear ha hb ih
      induction m with
      | zero => simp
      | succ m h => rw [sum_range_succ]; nlinarith
    rw [sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, min_self, ha, hb]
    nlinarith

theorem component {ι : Type*} (t : Finset ι) (m : ℕ) (a : ℕ → ι → ℕ)
    (ha : ∀ i ∈ range m, ∀ l ∈ t, a i l ≤ 1)
    (hb : ∀ i ∈ range m, ∑ l ∈ t, a i l ≤ i) :
    6*(∑ l ∈ t, (∑ i ∈ range m, a i l)^2) + 3*m^2 ≤ 2*m^3+m := by
  rw [expand, ← grid]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (sum_le_sum fun i hi =>
    sum_le_sum fun j hj => dot_bound t (a i) (a j) i j
      (ha i hi) (ha j hj) (hb i hi) (hb j hj))) _

end RoughParity.Packing
end

theorem Conjectures.Goldbach.TriangularIncidenceEnergy :
  (by
  classical
  exact ∀ (ι : Type) [DecidableEq ι] (m : ℕ) (A : ℕ → Finset ι),
    let J := Finset.range m
    let H := ∑ i ∈ J, ∑ j ∈ J, (A i ∩ A j).card
    (∀ i ∈ J, (A i).card ≤ i) →
    6*H + 3*m^2 ≤ 2*m^3+m ∧
    (6*H + 3*m^2 = 2*m^3+m ↔
      (∀ i ∈ J, (A i).card = i) ∧ ∀ i ∈ J, ∀ j ∈ J, i ≤ j → A i ⊆ A j)) := by
  classical
  intro ι _ m A J H h
  have bnd (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      (A i ∩ A j).card ≤ min i j := by
    exact le_min ((Finset.card_le_card Finset.inter_subset_left).trans (h i hi))
      ((Finset.card_le_card Finset.inter_subset_right).trans (h j hj))
  have row (i : ℕ) (hi : i ∈ J) :
      (∑ j ∈ J, (A i ∩ A j).card) ≤ ∑ j ∈ J, min i j :=
    Finset.sum_le_sum (bnd i hi)
  have top : H ≤ ∑ i ∈ J, ∑ j ∈ J, min i j := Finset.sum_le_sum row
  have eq : 6*(∑ i ∈ J, ∑ j ∈ J, min i j) + 3*m^2 = 2*m^3+m :=
    RoughParity.Packing.grid m
  refine ⟨by omega,?_⟩
  constructor
  · intro e
    have full : (∑ i ∈ J, ∑ j ∈ J, (A i ∩ A j).card) = ∑ i ∈ J, ∑ j ∈ J, min i j := by
      change H = _
      omega
    have hit (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
        (A i ∩ A j).card = min i j :=
      (Finset.sum_eq_sum_iff_of_le (bnd i hi)).mp
        ((Finset.sum_eq_sum_iff_of_le row).mp full i hi) j hj
    have can (i : ℕ) (hi : i ∈ J) : (A i).card = i := by simpa using hit i hi i hi
    refine ⟨can,?_⟩
    intro i hi j hj le
    have e' : A i ∩ A j = A i := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hit i hi j hj,min_eq_left le,can i hi])
    exact Finset.inter_eq_left.mp e'
  · rintro ⟨can,inc⟩
    have full : H = ∑ i ∈ J, ∑ j ∈ J, min i j := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rcases le_total i j with ll|ll
      · rw [Finset.inter_eq_left.mpr (inc i hi j hj ll),can i hi,min_eq_left ll]
      · rw [Finset.inter_comm,Finset.inter_eq_left.mpr (inc j hj i hi ll),can j hj,min_eq_right ll]
    rwa [full]
