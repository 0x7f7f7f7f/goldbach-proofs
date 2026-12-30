import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.ParametersNat
import Mathlib.Analysis.Real.Sqrt

namespace GS03Support.Parameters
noncomputable section

lemma sqrt_bounds {m N L d q : ℕ} (hm : 100 ≤ m) (hq : q = 6000*m)
    (hd : 2^(160*m) ≤ d) (hdu : d ≤ 2^(180*m))
    (hL : L+1 ≤ 2^(200*m)) (hn : 2^(6000*m) ≤ N) :
    4*(q:ℝ)*2^(40*m) ≤ Real.sqrt d ∧
    8*((L:ℝ)+1)*2^(40*m) ≤ Real.sqrt N ∧
    1000000*(d:ℝ) ≤ Real.sqrt N ∧
    (d:ℝ) ≤ (N:ℝ)/2^(10*m) := by
  have hp : 4*q*2^(40*m) ≤ 2^(50*m) :=
    power_product (power_product (by decide : 4 ≤ (2:ℕ)^2) (q_bound hm hq) (le_refl _))
      (le_refl _) (by omega)
  have hb : 8*(L+1)*2^(40*m) ≤ 2^(300*m) :=
    power_product (power_product (by decide : 8 ≤ (2:ℕ)^3) hL (le_refl _))
      (le_refl _) (by omega)
  have hc : 1000000*d ≤ 2^(300*m) :=
    power_product (by decide : 1000000 ≤ (2:ℕ)^20) hdu (by omega)
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, ?_⟩
  · rw [sq]
    exact_mod_cast le_trans (power_product hp hp (by omega)) hd
  · rw [sq]
    exact_mod_cast le_trans (power_product hb hb (by omega)) hn
  · rw [sq]
    exact_mod_cast le_trans (power_product hc hc (by omega)) hn
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast le_trans (power_product hdu (le_refl ((2:ℕ)^(10*m))) (by omega)) hn

lemma scales {m N L d q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L)
    (hz : 4*(q:ℝ)*2^(40*m) ≤ Real.sqrt d)
    (ht : 8*((L:ℝ)+1)*2^(40*m) ≤ Real.sqrt N)
    (hc : 1000000*(d:ℝ) ≤ Real.sqrt N) :
    let Z := q * Real.sqrt d
    let T := q * Real.sqrt N
    let v := (q:ℝ) / (8*(L+1:ℝ))
    v ≤ 1/4 ∧ v * ((L:ℝ)+1) ≤ (q:ℝ)/8 ∧
      Z^2 = (d:ℝ) * (q:ℝ)^2 ∧ T^2 = (N:ℝ) * (q:ℝ)^2 ∧
      Z * 2^(40*m) ≤ (1/4:ℝ) * d ∧ T * 2^(40*m) ≤ v * N ∧
      1000000 * (d:ℝ) * T ≤ N * (q:ℝ)^2 := by
  dsimp only
  have hql : (q:ℝ) ≤ L := by exact_mod_cast hqL
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · exact le_of_eq (by field_simp)
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  · nlinarith only [mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg d),
      Real.sq_sqrt (Nat.cast_nonneg d)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ = q * Real.sqrt N * (8 * ((L:ℝ)+1) * 2^(40*m)) := by ring
      _ ≤ q * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = q * (N:ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · calc
      _ ≤ Real.sqrt N * (q * Real.sqrt N) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (N:ℝ) * q := by
        rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hq'] : (q:ℝ) ≤ (q:ℝ)^2)
          (Nat.cast_nonneg _)

end
end GS03Support.Parameters
