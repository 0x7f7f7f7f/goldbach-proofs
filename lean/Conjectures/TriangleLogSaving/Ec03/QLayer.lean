import Conjectures.TriangleLogSaving.Ec03.QDelete

open Finset ArithmeticFunction Filter
noncomputable section
namespace EC03.Q

def Rich (P : Parts) : Prop := ∀ T ⊆ P, T.card < 1999 → 1381 ≤ mass (P \ T)

variable {P : Parts}

theorem rich_of_mass (hp : ∀ p ∈ P, 2000 ≤ p) (hm : 1382 ≤ mass P) : Rich P := by
  intro T ht hT
  have hsum : mass (P \ T) + mass T = mass P := by
    rw [mass,mass,mass,sum_sdiff_eq_sub ht,sub_add_cancel]
  have hcard : (T.card:ℝ) < 1999 := by exact_mod_cast hT
  have hh : mass T ≤ (T.card:ℝ) * (1/2000) := by
    refine (sum_le_sum (s := T) (g := fun _ => (1:ℝ)/2000) (fun p h => ?_)).trans_eq ?_
    · exact (show (p:ℝ)⁻¹ ≤ 1/2000 from by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp p (ht h)))
    · simp
  linarith

theorem Rich.growth (h : Rich P) : (2:ℝ)^3808 ≤ 2^1999 * layer P 1999 := by
  have hh : ((2^3808 * Nat.factorial 1999 : ℕ) : ℝ) ≤ ((2762^1999:ℕ):ℝ) :=
    Nat.cast_le.mpr numerical
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hh
  have hf : 0 < ((Nat.factorial 1999:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_right _ hf
  refine hh.trans ?_
  rw [show (2762:ℝ)=2*1381 by norm_num, mul_pow]
  refine (mul_le_mul_of_nonneg_left (layer_lower P 1999 h)
    (by positivity : (0:ℝ) ≤ 2^1999)).trans_eq ?_
  rw [mul_comm (Nat.factorial 1999:ℝ),mul_assoc]

theorem Rich.prev (h : Rich P) : layer P 1998 ≤ 2 * layer P 1999 := by
  have hh : 1381 * layer P 1998 ≤ (((1998:ℕ):ℝ)+1) * layer P (1998+1) := by
    rw [layer_step, layer, Finset.mul_sum]
    refine sum_le_sum fun T ht => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h _ hs (by omega)) (wt_nonneg _)
  rw [show 1998 + 1 = (1999:ℕ) by rfl] at hh
  rw [Nat.cast_ofNat] at hh
  linarith [layer_nonneg P 1999]

end EC03.Q
