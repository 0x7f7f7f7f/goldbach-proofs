import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A strict lower bound for one fibre. We apply the real-valued pigeonhole
principle on the positive integers up to the largest possible output.
-/

open Finset
namespace EC02

private theorem fibre_budget {X Z l γ N : ℝ}
    (hX : 0 < X) (hZ : 0 < Z) (hl : 0 < l) (hg : 0 < γ)
    (hs : γ * X ^ 2 ≤ Z * N * l ^ 2) :
    (75 * Z * X) * (γ / (2 * 75 ^ 2 * Z ^ 3) * (75 * Z * X) / l ^ 2) < N := by
  apply (mul_lt_mul_iff_right₀ (show 0 < Z * l ^ 2 by positivity)).mp
  calc
    _ = γ * X ^ 2 / 2 := by field_simp
    _ < γ * X ^ 2 := half_lt_self (by positivity)
    _ ≤ Z * N * l ^ 2 := hs
    _ = _ := by ring

theorem pick_many {α : Type} (S : Finset α) (f : α → ℕ) (X Z : ℕ) (l γ : ℝ)
    (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hl : 0 < l) (hg : 0 < γ)
    (hf : ∀ a ∈ S, 1 ≤ f a ∧ f a ≤ 75 * Z * X ∧ l ≤ 1 + Real.log (f a))
    (hs : γ * (X : ℝ) ^ 2 ≤ (Z : ℝ) * (S.card : ℝ) * l ^ 2) :
    ∃ n : ℕ, (S.filter fun a => f a = n).Nonempty ∧
      γ / (2 * 75 ^ 2 * (Z : ℝ) ^ 3) * n / (1 + Real.log n) ^ 2 <
        ((S.filter fun a => f a = n).card : ℝ) := by
  let L := 75 * Z * X
  let c := γ / (2 * 75 ^ 2 * (Z : ℝ) ^ 3)
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X from hX)
  have hZ' : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z from hZ)
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (by decide) hZ) hX
  have hc : 0 < c := by unfold c; positivity
  have hmap (a : α) (ha : a ∈ S) : f a ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf a ha).1, (hf a ha).2.1⟩
  have hb : (Icc 1 L).card • (c * (L : ℝ) / l ^ 2) < (S.card : ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    simpa only [L, c, Nat.cast_mul, Nat.cast_ofNat] using fibre_budget hX' hZ' hl hg hs
  obtain ⟨n, hn, hncard⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hmap hb
  have hpos : 0 < ((S.filter fun a => f a = n).card : ℝ) := lt_trans (by positivity) hncard
  have hne : (S.filter fun a => f a = n).Nonempty := card_pos.mp (by exact_mod_cast hpos)
  refine ⟨n, hne, lt_of_le_of_lt ?_ hncard⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haS, haf⟩ := mem_filter.mp ha
  have hlog : l ≤ 1 + Real.log n := haf ▸ (hf a haS).2.2
  have hnL : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
  calc
    c * n / (1 + Real.log n) ^ 2 ≤ c * n / l ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl.le hlog 2)
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnL hc.le) (sq_nonneg _)

end EC02
