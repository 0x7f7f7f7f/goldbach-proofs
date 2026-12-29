import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Degree
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Covariant

noncomputable section
open scoped Classical
namespace MCV

-- The factor from the adjugates contributes b powers of the determinant.
-- After removing them the remainder modulo B costs at most 27 times B in degree.
private theorem split_exponent {B a b k : ℕ} (hB : 0 < B)
    (hk : (1 + B * (27 + 27 * B)) * (a+b+1) ≤ k) :
    ∃ n r : ℕ, k = B*n + (r+b) ∧ a + 26*b + 27*r ≤ n ∧ 0 < n := by
  let n := (k-b) / B
  let r := Nat.mod (k-b) B
  have hr : r < B := Nat.mod_lt _ hB
  have he : r + B*n = k-b := Nat.mod_add_div _ _
  rw [add_mul, one_mul, mul_assoc] at hk
  have hn : (27 + 27 * B) * (a+b+1) ≤ n := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    rw [mul_comm]
    omega
  have hd : a + 26*b + 27*r ≤ (27 + 27 * B) * (a+b+1) := by
    have hmul := Nat.mul_le_mul_left (27*B) (show 1 ≤ a+b+1 by omega)
    rw [add_mul]
    omega
  exact ⟨n, r, by omega, hd.trans hn, lt_of_lt_of_le (by positivity) hn⟩

theorem all_large {c : Cub ℚ} (ht : Testing c) (hs : Saturates c) :
    ∃ A, 0 < A ∧ AllLarge c A := by
  obtain ⟨B, hB, hsat⟩ := hs
  refine ⟨1 + B * (27 + 27 * B), by omega, ?_⟩
  intro a b F hF k hk x y
  obtain ⟨n, r, he, hd, hn⟩ := split_exponent hB hk
  have hmem := hsat n (gen.det ^ r * cov F x y) ((cov_degree F x y r).trans hd)
    (cov_descends ht F hF x y r)
  have heq : (fun M : Mat ℚ => M.det ^ k * act M (M⁻¹).transpose F x y) =
      (fun M : Mat ℚ => M.det ^ (B*n) * ev M (gen.det ^ r * cov F x y)) := by
    funext M
    by_cases hM : M.det = 0
    · have hBn := Nat.mul_pos hB hn
      have hk0 : k ≠ 0 := by omega
      rw [hM, zero_pow hk0, zero_pow hBn.ne', zero_mul, zero_mul]
    · rw [eval_cov F x y r M hM, he, pow_add, mul_assoc]
  rw [heq]
  exact hmem

end MCV
