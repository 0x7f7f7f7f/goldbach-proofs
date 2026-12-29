import Conjectures.TriangleLogSaving.Ek01.Scale
import Mathlib.Tactic.Ring

noncomputable section
namespace EK01

private theorem absorb_real {γ W Y Z X P : ℝ}
    (hY : 1 ≤ Y) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hp : P ≤ 200*X)
    (hg : 0 < γ) (hl : 0 < Real.log Y)
    (hm : 1 / (200000000 * Real.log Y) ≤ W)
    (hy : 320000 * Z * 200000000 ≤ γ * Y) :
    Z * (4*P^2*W/Y^52) ≤ γ/2 * X^2 * W^2 := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hW : 0 < W := lt_of_lt_of_le (by positivity) hm
  have hw : 1 ≤ W * (200000000 * Y) := by
    rw [← div_le_iff₀ (by positivity : 0 < 200000000 * Y)]
    exact (one_div_le_one_div_of_le (by positivity : 0 < 200000000 * Real.log Y)
      (mul_le_mul_of_nonneg_left (Real.log_le_self hY'.le) (by norm_num))).trans hm
  have hb : 320000 * Z ≤ γ * W * Y^52 := by
    calc
      _ ≤ 320000 * Z * (W * (200000000 * Y)) :=
        le_mul_of_one_le_right (by positivity) hw
      _ = (320000 * Z * 200000000) * (W * Y) := by ring
      _ ≤ (γ * Y) * (W * Y) := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = γ * W * Y^2 := by ring
      _ ≤ γ * W * Y^52 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hY (by decide : 2 ≤ 52)) (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hY' 52)]
  calc
    _ ≤ Z * (4*(200*X)^2*W) := by gcongr
    _ = 320000 * Z * (X^2 * W/2) := by ring
    _ ≤ γ * W * Y^52 * (X^2 * W/2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem absorb {γ W : ℝ} {Y Z d P : ℕ} (s : Scale Y Z d P)
    (hg : 0 < γ) (hm : 1 / (200000000 * Real.log Y) ≤ W)
    (hy : 320000 * (Z:ℝ) * 200000000 ≤ γ * (Y:ℝ)) :
    (Z:ℝ) * (4*(P:ℝ)^2*W/(Y:ℝ)^52) ≤ γ/2 * ((Y^2000:ℕ):ℝ)^2 * W^2 := by
  have hp := (Nat.cast_le (α := ℝ)).mpr s.pup
  rw [Nat.cast_mul, Nat.cast_ofNat] at hp
  exact absorb_real (s.hlog.trans (Real.log_le_self (Nat.cast_nonneg Y))) (Nat.cast_nonneg Z) (Nat.cast_nonneg P)
    hp hg (zero_lt_one.trans_le s.hlog) hm hy

end EK01
