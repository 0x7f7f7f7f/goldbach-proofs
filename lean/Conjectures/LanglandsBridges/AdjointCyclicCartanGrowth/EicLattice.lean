import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.EicCommon

noncomputable section
open scoped Classical
namespace EIC

theorem D_add_left (a b c : L) : D (a + b) c = D a c + D b c := by
  simp only [D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

theorem D_add_right (a b c : L) : D a (b + c) = D a b + D a c := by
  simp only [D, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

theorem D_smul_left (z : ℤ) (a b : L) : D (z • a) b = z * D a b := by
  simp only [D, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_sub, Finset.mul_sum, mul_assoc]

theorem D_smul_right (z : ℤ) (a b : L) : D a (z • b) = z * D a b := by
  simp only [D, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_sub, Finset.mul_sum, mul_left_comm _ z]

theorem D_neg_left (a b : L) : D (-a) b = -D a b := by
  simpa using D_smul_left (-1) a b

theorem D_neg_right (a b : L) : D a (-b) = -D a b := by
  simpa using D_smul_right (-1) a b

theorem D_sub_left (a b c : L) : D (a - b) c = D a c - D b c := by
  rw [sub_eq_add_neg, D_add_left, D_neg_left, sub_eq_add_neg]

theorem D_sub_right (a b c : L) : D a (b - c) = D a b - D a c := by
  rw [sub_eq_add_neg, D_add_right, D_neg_right, sub_eq_add_neg]

theorem D_zero_left (a : L) : D 0 a = 0 := by simp [D]

theorem D_zero_right (a : L) : D a 0 = 0 := by simp [D]

theorem ip_comm (a b : L) : ip a b = ip b a := by
  exact add_comm _ _

theorem ip_add_left (a b c : L) : ip (a + b) c = ip a c + ip b c := by
  simp only [ip, D_add_left, D_add_right]
  abel

theorem ip_add_right (a b c : L) : ip a (b + c) = ip a b + ip a c := by
  rw [ip_comm, ip_add_left, ip_comm b, ip_comm c]

theorem ip_smul_left (z : ℤ) (a b : L) : ip (z • a) b = z * ip a b := by
  rw [ip, D_smul_left, D_smul_right, ip, mul_add]

theorem ip_smul_right (z : ℤ) (a b : L) : ip a (z • b) = z * ip a b := by
  rw [ip_comm, ip_smul_left, ip_comm b]

theorem ip_neg_left (a b : L) : ip (-a) b = -ip a b := by
  simpa using ip_smul_left (-1) a b

theorem ip_neg_right (a b : L) : ip a (-b) = -ip a b := by
  simpa using ip_smul_right (-1) a b

theorem ip_sub_left (a b c : L) : ip (a - b) c = ip a c - ip b c := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left, sub_eq_add_neg]

theorem ip_sub_right (a b c : L) : ip a (b - c) = ip a b - ip a c := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right, sub_eq_add_neg]

theorem ip_zero_left (a : L) : ip 0 a = 0 := by
  rw [ip, D_zero_left, D_zero_right, zero_add]

theorem ip_zero_right (a : L) : ip a 0 = 0 := by rw [ip_comm, ip_zero_left]

theorem ht_add (a b : L) : ht (a + b) = ht a + ht b := by
  simp only [ht, Pi.add_apply, Finset.sum_add_distrib]

theorem ht_neg (a : L) : ht (-a) = -ht a := by
  simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]

theorem ht_smul (z : ℤ) (a : L) : ht (z • a) = z * ht a := by
  simp only [ht, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]

theorem wt_add (κ : I → ℕ) (a b : L) : wt κ (a + b) = wt κ a + wt κ b := by
  simp only [wt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem wt_neg (κ : I → ℕ) (a : L) : wt κ (-a) = -wt κ a := by
  simp only [wt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem wt_smul (κ : I → ℕ) (z : ℤ) (a : L) : wt κ (z • a) = z * wt κ a := by
  simp only [wt, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Finset.mul_sum, mul_assoc]

-- Completing squares along the three arms leaves a positive multiple of the central square.
private theorem norm_squares (a : L) : 120 * D a a =
    2 * (a 0) ^ 2 + 30 * (2 * a 1 - a 0) ^ 2 +
    10 * (3 * a 2 - 2 * a 0) ^ 2 + 30 * (2 * a 3 - a 2) ^ 2 +
    3 * (5 * a 4 - 4 * a 0) ^ 2 + 5 * (4 * a 5 - 3 * a 4) ^ 2 +
    10 * (3 * a 6 - 2 * a 5) ^ 2 + 30 * (2 * a 7 - a 6) ^ 2 := by
  simp [D, Fin.sum_univ_succ]
  ring

theorem norm_pos (a : L) (ha : a ≠ 0) : 0 < D a a := by
  by_contra hn
  have hz :
      (a 0) ^ 2 = 0 ∧ (2 * a 1 - a 0) ^ 2 = 0 ∧
      (3 * a 2 - 2 * a 0) ^ 2 = 0 ∧ (2 * a 3 - a 2) ^ 2 = 0 ∧
      (5 * a 4 - 4 * a 0) ^ 2 = 0 ∧ (4 * a 5 - 3 * a 4) ^ 2 = 0 ∧
      (3 * a 6 - 2 * a 5) ^ 2 = 0 ∧ (2 * a 7 - a 6) ^ 2 = 0 := by
    have h := norm_squares a
    have h₀ := sq_nonneg (a 0)
    have h₁ := sq_nonneg (2 * a 1 - a 0)
    have h₂ := sq_nonneg (3 * a 2 - 2 * a 0)
    have h₃ := sq_nonneg (2 * a 3 - a 2)
    have h₄ := sq_nonneg (5 * a 4 - 4 * a 0)
    have h₅ := sq_nonneg (4 * a 5 - 3 * a 4)
    have h₆ := sq_nonneg (3 * a 6 - 2 * a 5)
    have h₇ := sq_nonneg (2 * a 7 - a 6)
    omega
  simp only [sq_eq_zero_iff] at hz
  have hall : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 := by omega
  apply ha
  rcases hall with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

theorem rt_e (i : I) : Rt (e i) := by
  revert i
  decide +kernel

theorem rt_neg {a : L} (h : Rt a) : Rt (-a) := by
  rw [Rt, D_neg_left, D_neg_right, neg_neg]
  exact h

theorem rt_ne_zero {a : L} (h : Rt a) : a ≠ 0 := by
  rintro rfl
  rw [Rt, D_zero_left] at h
  exact zero_ne_one h

theorem ip_self {a : L} (h : Rt a) : ip a a = 2 := by
  unfold Rt at h
  norm_num [ip, h]

private theorem D_root_add {a b : L} (ha : Rt a) (hb : Rt b) :
    D (a + b) (a + b) = 2 + ip a b := by
  unfold Rt at ha hb
  rw [D_add_left, D_add_right, D_add_right, ha, hb, ip]
  omega

private theorem D_root_sub {a b : L} (ha : Rt a) (hb : Rt b) :
    D (a - b) (a - b) = 2 - ip a b := by
  rw [sub_eq_add_neg, D_root_add ha (rt_neg hb), ip_neg_right, sub_eq_add_neg]

theorem ip_bound {a b : L} (ha : Rt a) (hb : Rt b) (hn : b ≠ a) (hm : b ≠ -a) :
    -1 ≤ ip a b ∧ ip a b ≤ 1 := by
  have hp := norm_pos (a + b) (fun h => hm (eq_neg_of_add_eq_zero_right h))
  have hq := norm_pos (a - b) (sub_ne_zero.mpr (Ne.symm hn))
  rw [D_root_add ha hb] at hp
  rw [D_root_sub ha hb] at hq
  omega

theorem rt_add_iff {a b : L} (ha : Rt a) (hb : Rt b) : Rt (a + b) ↔ ip a b = -1 := by
  rw [Rt, D_root_add ha hb]
  omega

theorem rt_sub_iff {a b : L} (ha : Rt a) (hb : Rt b) : Rt (a - b) ↔ ip a b = 1 := by
  rw [Rt, D_root_sub ha hb]
  omega

end EIC
