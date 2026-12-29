import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- A uniform residue count forces an integral factor of a translation
polynomial. The second polynomial acts on the resulting periodic sequence
as multiplication by the number of columns. -/

namespace TilingPlane
open Finset

def arc (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ j ∈ range 14, f (x + j)

def slip (n : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ k ∈ range (n / 14), (f (x + n % 14 + 14*k + 1) - f (x + n % 14 + 14*k))

theorem slip_arc (n : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    arc (slip n f) x = f (x+n) - f (x+n % 14) := by
  unfold arc slip
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range (n / 14),
        (f (x + n % 14 + 14*(k+1)) - f (x + n % 14 + 14*k)) := by
      apply sum_congr rfl
      intro k _
      convert sum_range_sub (fun j => f (x + j + n % 14 + 14*k)) 14 using 1
      · apply sum_congr rfl
        intro i _
        congr 2
        omega
      · congr 2; omega
    _ = _ := by
      rw [sum_range_sub (fun k => f (x+n % 14+14*k))]
      congr 2; omega

variable {I : Type} [Fintype I]

def divide (a : I → ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  15 * f x + ∑ i, slip (a i) f x

lemma divide_arc (a : I → ℕ) (f : ℕ → ℤ)
    (ha : ∀ g : ℕ → ℤ, ∑ i, g (a i % 14) = 15 * ∑ j ∈ range 14, g j) (x : ℕ) :
    arc (divide a f) x = ∑ i, f (x + a i) := by
  unfold arc divide
  rw [sum_add_distrib, ← Finset.mul_sum, sum_comm (s := range 14) (t := univ)]
  change _ + (∑ i, arc (slip (a i) f) x) = _
  simp only [slip_arc, sum_sub_distrib]
  rw [ha (fun j => f (x+j))]
  ring

lemma divide_const (a b : I → ℕ) (f : ℕ → ℤ) (C : ℤ)
    (hb : ∀ x, ∑ i, f (x + b i) = C) (x : ℕ) :
    ∑ i, divide a f (x + b i) = 15 * C := by
  unfold divide
  rw [sum_add_distrib, ← Finset.mul_sum, hb]
  apply add_eq_left.mpr
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  unfold slip
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  rw [sum_sub_distrib]
  have u := hb (x + a i % 14 + 14*k + 1)
  have v := hb (x + a i % 14 + 14*k)
  refine sub_eq_zero.mpr (Eq.trans ?_ (Eq.trans (u.trans v.symm) ?_))
  · apply sum_congr rfl
    intro j _
    congr 1; omega
  · apply sum_congr rfl
    intro j _
    congr 1; omega

lemma arc_step (f : ℕ → ℤ) (x : ℕ) :
    arc f (x+1) - arc f x = f (x+14) - f x := by
  unfold arc
  rw [← sum_sub_distrib]
  convert sum_range_sub (fun j => f (x + j)) 14 using 1
  · apply sum_congr rfl
    intro j _
    rw [add_right_comm x 1, add_assoc]

lemma arc_period (f : ℕ → ℤ) (C : ℤ) (h : ∀ x, arc f x = C) (x k : ℕ)
    (hk : 14 ∣ k) : f (x+k) = f x := by
  obtain ⟨j,rfl⟩ := hk
  induction j with
  | zero => simp
  | succ j ih =>
    have e := arc_step f (x+14*j)
    rw [h, h, sub_self] at e
    rw [Nat.mul_succ, ← add_assoc]
    exact (sub_eq_zero.mp e.symm).trans ih

theorem divide_fourteen [Nonempty I] (a b : I → ℕ) (f : ℕ → ℤ) (C : ℤ)
    (ha : ∀ g : ℕ → ℤ, ∑ i, g (a i % 14) = 15 * ∑ j ∈ range 14, g j)
    (hb : ∀ i, 14 ∣ b i)
    (hp : ∀ x, ∑ i, f (x + a i) = C)
    (hq : ∀ x, ∑ i, f (x + b i) = C) : 14 ∣ C := by
  have e : ∀ x, arc (divide a f) x = C := fun x => (divide_arc a f ha x).trans (hp x)
  have hc : ∀ x, (Fintype.card I : ℤ) * divide a f x = 15 * C := by
    intro x
    have u := divide_const a b f C hq x
    simp only [fun i => arc_period _ _ e x (b i) (hb i), sum_const, card_univ,
      nsmul_eq_mul] at u
    exact u
  have he : ∀ x, divide a f x = divide a f 0 := by
    intro x
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := I)) ((hc x).trans (hc 0).symm)
  refine ⟨divide a f 0, ?_⟩
  rw [← e 0, arc]
  simp only [he, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]

end TilingPlane
