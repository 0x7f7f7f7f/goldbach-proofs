import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeEdgeLog

noncomputable section
namespace EG02.Cube

variable {Y Z d P : ℕ}

theorem factor_low (s : Scale Y Z d P) {a p i j : ℕ}
    (ha : Y^2000 ≤ a*p) (hp : p ≤ Y^j) (hij : i+j = 2000) : Y^i ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ (s.ypow j)
  rw [← pow_add, hij]
  exact ha.trans (Nat.mul_le_mul_left a hp)

theorem factor_high (s : Scale Y Z d P) {a p i j : ℕ}
    (ha : a*p ≤ Y^2001) (hp : Y^j < p) (hij : i+j = 2001) : a ≤ Y^i := by
  apply Nat.le_of_mul_le_mul_right _ (s.ypow j)
  rw [← pow_add, hij]
  exact (Nat.mul_le_mul_left a hp.le).trans ha

theorem large_power (s : Scale Y Z d P) {a i n j m : ℕ}
    (hn : n ≤ Y^m) (ha : Y^i ≤ a) (hij : m < i*j) : n < a^j := by
  have h1 : Y^m < Y^(i*j) := Nat.pow_lt_pow_right s.hy hij
  rw [pow_mul] at h1
  exact (hn.trans_lt h1).trans_le (Nat.pow_le_pow_left ha j)

theorem small_power (s : Scale Y Z d P) {b i n j m : ℕ}
    (hn : Y^m ≤ n) (hb : b ≤ Y^i) (hij : i*j ≤ m) : b^j ≤ n := by
  have h1 : Y^(i*j) ≤ Y^m := Nat.pow_le_pow_right s.ypos hij
  rw [pow_mul] at h1
  exact (Nat.pow_le_pow_left hb j).trans (h1.trans hn)

theorem factor_pos (s : Scale Y Z d P) {a u : ℕ} (ha : Y^u ≤ a) : 0 < a :=
  (s.ypow u).trans_le ha

theorem factor_gap (s : Scale Y Z d P) {a b n u v : ℕ}
    (hlo : Y^2000 ≤ n) (hn : n ≤ 75*Z*Y^2000) (ha : a ≤ Y^u) (hb : Y^v ≤ b)
    (huv : u+1 < v) :
    (a : ℝ) * Real.exp ((1 + Real.log n)^(3/50 : ℝ)) < b := by
  have hgap : a * Y < b := by
    refine (Nat.mul_le_mul_right Y ha).trans_lt ?_
    rw [← pow_succ]
    exact (Nat.pow_lt_pow_right s.hy huv).trans_le hb
  have hcast := (Nat.cast_lt (α := ℝ)).mpr hgap
  rw [Nat.cast_mul] at hcast
  exact (mul_le_mul_of_nonneg_left (edge_exp s hlo hn) (Nat.cast_nonneg _)).trans_lt hcast

end EG02.Cube
