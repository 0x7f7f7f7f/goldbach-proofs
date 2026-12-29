import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferIntervalBasic

/-!
Count one divisor at a time and sum. This argument does not require the
sets of multiples for different divisors to be disjoint.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Transfer

private theorem interval_count {X A m n : ℕ} (hL : 0 < A * m) (hsmall : 16 * A * m ≤ X)
    (hlo : X / (8 * (A * m)) ≤ n) (hhi : n ≤ 2 * X / (A * m) + 1) :
    X ≤ 16 * (A * m) * n ∧ A * m * n ≤ 3 * X := by
  let L := A * m
  have hX : 16 * L ≤ X := by simpa only [L, mul_assoc] using hsmall
  have h₈ : 0 < 8 * L := by dsimp only [L]; positivity
  have hq : 1 ≤ X / (8 * L) := (Nat.le_div_iff_mul_le h₈).mpr (by omega)
  change X / (8 * L) ≤ n at hlo
  change n ≤ 2 * X / L + 1 at hhi
  constructor
  · calc
      X ≤ 8 * L * (X / (8 * L) + 1) := (Nat.lt_mul_div_succ X h₈).le
      _ ≤ 8 * L * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * L * n := by ring
  · calc
      L * n ≤ L * (2 * X / L + 1) := Nat.mul_le_mul_left L hhi
      _ = L * (2 * X / L) + L := by rw [mul_add, mul_one]
      _ ≤ 2 * X + L := Nat.add_le_add_right (Nat.mul_div_le _ _) _
      _ ≤ 3 * X := by omega

private theorem hit_ratio {X A m : ℕ} (hX : 0 < X) (hA : 1 ≤ A)
    (hp : 100 * X < P) (hp' : P ≤ 200 * X) (hm : Odd m) (hs : 16 * A * m ≤ X) :
    (m : ℝ)⁻¹ / 3200 ≤ (A : ℝ) * ((hits P X A m).card / (P : ℝ)) ∧
    (A : ℝ) * ((hits P X A m).card / (P : ℝ)) ≤ (m : ℝ)⁻¹ := by
  let n := (hits P X A m).card
  have h := interval_count (Nat.mul_pos hA hm.pos) hs
    (hits_lower hA hm hp) (hits_upper hA hm)
  have hlow : P ≤ 3200 * A * m * n := by
    calc
      P ≤ 200 * X := hp'
      _ ≤ 200 * (16 * (A * m) * n) := Nat.mul_le_mul_left _ h.1
      _ = 3200 * A * m * n := by ring
  have hhigh : A * m * n ≤ P := h.2.trans (by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm.pos
  have hp₀ : 0 < P := lt_trans (Nat.mul_pos (by decide) hX) hp
  have hp'' : 0 < (P : ℝ) := by exact_mod_cast hp₀
  rw [← one_div, div_div, ← mul_div_assoc]
  constructor
  · refine (div_le_div_iff₀ (by positivity) hp'').mpr ?_
    rw [one_mul]
    calc
      (P : ℝ) ≤ 3200 * (A : ℝ) * (m : ℝ) * (n : ℝ) := by exact_mod_cast hlow
      _ = (A : ℝ) * (n : ℝ) * ((m : ℝ) * 3200) := by ring
  · refine (div_le_div_iff₀ hp'' hm').mpr ?_
    rw [one_mul]
    calc
      (A : ℝ) * (n : ℝ) * (m : ℝ) = (A : ℝ) * (m : ℝ) * (n : ℝ) := by ring
      _ ≤ (P : ℝ) := by exact_mod_cast hhigh

theorem slice_sum (X A : ℕ) (S : Finset ℕ) :
    (A : ℝ) * (𝔼 x : ZMod P, slice X A S x) =
      ∑ m ∈ S, (A : ℝ) * ((hits P X A m).card / (P : ℝ)) := by
  have hslice (x : ZMod P) : slice X A S x =
      ∑ m ∈ S, if slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val then (1 : ℝ) else 0 := by
    by_cases h : slab X A x.val <;> simp [slice, h, mults]
  simp_rw [hslice]
  rw [expect_sum_comm, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_boole]
  rfl

end Transfer

theorem slice_bounds (X A : ℕ) (S : Finset ℕ) (hX : 0 < X) (hA : 1 ≤ A)
    (hp : 100 * X < P) (hp' : P ≤ 200 * X) (hs : ∀ m ∈ S, Odd m ∧ 16 * A * m ≤ X) :
    mass S / 3200 ≤ (A : ℝ) * (𝔼 x : ZMod P, slice X A S x) ∧
    (A : ℝ) * (𝔼 x : ZMod P, slice X A S x) ≤ mass S := by
  have h (m : ℕ) (hm : m ∈ S) :=
    Transfer.hit_ratio hX hA hp hp' (hs m hm).1 (hs m hm).2
  rw [Transfer.slice_sum, mass, sum_div]
  exact ⟨sum_le_sum fun m hm => (h m hm).1, sum_le_sum fun m hm => (h m hm).2⟩

end EG02
