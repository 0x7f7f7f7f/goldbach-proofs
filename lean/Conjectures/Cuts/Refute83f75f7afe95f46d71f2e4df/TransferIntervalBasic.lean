import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Tactic.Ring

/-!
Residue classes in a short interval. The interval is strictly below the
modulus, so counting via the natural representative introduces no wraparound.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02

def slab (X A t : ℕ) : Prop := X ≤ A * t ∧ A * t ≤ 2 * X ∧ t % 4 = 1

instance slabDecidable (X A t : ℕ) : Decidable (slab X A t) := by
  unfold slab
  infer_instance

def slice {P : ℕ} [Fact P.Prime] (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : ℝ :=
  if slab X A x.val then mults S x else 0

variable {P : ℕ} [Fact P.Prime]

omit [Fact P.Prime] in
private theorem div_count_nonneg (S : Finset ℕ) (x : ZMod P) : 0 ≤ mults S x := by
  unfold mults
  refine sum_nonneg fun m _ => ?_
  split <;> simp

theorem slice_le (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : slice X A S x ≤ mults S x := by
  unfold slice
  split
  · exact le_rfl
  · exact div_count_nonneg _ _

theorem slice_nonneg (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : 0 ≤ slice X A S x := by
  unfold slice
  split
  · exact div_count_nonneg _ _
  · exact le_rfl

namespace Transfer

def hits (P : ℕ) [Fact P.Prime] (X A m : ℕ) : Finset (ZMod P) :=
  univ.filter fun x => slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val

theorem mem_hits {X A m : ℕ} {x : ZMod P} :
    x ∈ hits P X A m ↔ slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val := by
  simp only [hits, mem_filter, mem_univ, true_and]

private def tick (X L m j : ℕ) : ℕ :=
  4 * (X / (4 * L) + 1) + m % 4 + 4 * j

private theorem tick_mod {m : ℕ} (hm : Odd m) (X L j : ℕ) :
    m * tick X L m j % 4 = 1 := by
  have h : tick X L m j % 4 = m % 4 := by unfold tick; omega
  rw [Nat.mul_mod, h]
  have hm' := Nat.odd_iff.mp hm
  rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h₁ | h₁ <;> norm_num [h₁]

private theorem tick_bounds {X L j : ℕ} (hL : 0 < L) (m : ℕ) (hj : j < X / (8 * L)) :
    X ≤ L * tick X L m j ∧ L * tick X L m j ≤ 2 * X := by
  constructor
  · calc
      X ≤ 4 * L * (X / (4 * L) + 1) := (Nat.lt_mul_div_succ X (by positivity)).le
      _ = L * (4 * (X / (4 * L) + 1)) := by ring
      _ ≤ L * tick X L m j := Nat.mul_le_mul_left _ (by unfold tick; omega)
  · calc
      L * tick X L m j ≤ L * (4 * (X / (4 * L)) + 8 * (j + 1)) :=
        Nat.mul_le_mul_left _ (by unfold tick; omega)
      _ = 4 * L * (X / (4 * L)) + (j + 1) * (8 * L) := by ring
      _ ≤ X + X := Nat.add_le_add (Nat.mul_div_le _ _)
        ((Nat.le_div_iff_mul_le (by positivity : 0 < 8 * L)).mp hj)
      _ = 2 * X := (two_mul _).symm

theorem hits_lower {X A m : ℕ} (hA : 1 ≤ A) (hm : Odd m) (hp : 100 * X < P) :
    X / (8 * (A * m)) ≤ (hits P X A m).card := by
  have hL := Nat.mul_pos hA hm.pos
  let u (j : ℕ) := m * tick X (A * m) m j
  let f (j : ℕ) : ZMod P := u j
  have hu (j : ℕ) (hj : j < X / (8 * (A * m))) : slab X A (u j) := by
    have hh := tick_bounds hL m hj
    rw [mul_assoc] at hh
    exact ⟨hh.1, hh.2, tick_mod hm X (A * m) j⟩
  have hf (j : ℕ) (hj : j < X / (8 * (A * m))) : (f j).val = u j := by
    have h := (hu j hj).2.1
    have ht : u j ≤ A * u j := Nat.le_mul_of_pos_left _ hA
    exact ZMod.val_natCast_of_lt (by omega)
  refine le_card_of_inj_on_range f ?_ ?_
  · intro j hj
    rw [mem_hits, hf j hj]
    exact ⟨hu j hj, by have := (hu j hj).2.2; omega, dvd_mul_right _ _⟩
  · intro i hi j hj hij
    have h := congrArg ZMod.val hij
    rw [hf i hi, hf j hj] at h
    have hh := Nat.mul_left_cancel hm.pos h
    unfold tick at hh
    omega

theorem hits_upper {X A m : ℕ} (hA : 1 ≤ A) (hm : Odd m) :
    (hits P X A m).card ≤ 2 * X / (A * m) + 1 := by
  have hL := Nat.mul_pos hA hm.pos
  let q (x : ZMod P) := x.val / m
  have hq (x : ZMod P) (hx : x ∈ hits P X A m) : q x * m = x.val :=
    Nat.div_mul_cancel (mem_hits.mp hx).2.2
  have h : (hits P X A m).card ≤ (range (2 * X / (A * m) + 1)).card := by
    refine card_le_card_of_injOn q ?_ ?_
    · intro x hx
      rw [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hL]
      calc
        _ = A * (q x * m) := by ac_rfl
        _ = A * x.val := by rw [hq x hx]
        _ ≤ _ := (mem_hits.mp hx).1.2.1
    · intro x hx y hy heq
      exact ZMod.val_injective P ((hq x hx).symm.trans ((congrArg (· * m) heq).trans (hq y hy)))
  simpa only [card_range] using h

end Transfer
end EG02
