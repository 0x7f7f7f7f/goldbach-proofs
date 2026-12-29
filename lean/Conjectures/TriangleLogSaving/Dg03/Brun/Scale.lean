import Conjectures.TriangleLogSaving.Dg03.Brun.Budget

namespace Dg03.Brun
noncomputable section

private lemma depth {r : ℕ} (hr : 16 ≤ r) : 3 * (2 * r^8 + 1) ≤ r^10 := by
  have h₁ : 1 ≤ r^8 := one_le_pow₀ (by omega)
  have h₂ : 16 ≤ r^2 := hr.trans (Nat.le_self_pow (by decide) _)
  have h₃ := Nat.mul_le_mul_left (r^8) h₂
  rw [show (10:ℕ) = 8 + 2 by rfl, pow_add]
  omega

lemma setup_size {l r : ℕ} (hr : 16 ≤ r) (hl : r^20 ≤ l) :
    r^10 ≤ l / r^10 ∧
    2^(2*r^8+1) ≤ (2:ℕ)^(r^10) ∧
    (2^(l / r^10) : ℕ)^3 ≤ 2^l ∧
    (2^(l / r^10) : ℕ)^(2*(2*r^8+1)) * 2^(2*r^8+1) ≤ 2^l := by
  let a := r^10
  let b := l / a
  let D := 2*r^8+1
  have hr' : 0 < r := by omega
  have ha : 0 < a := pow_pos hr' _
  have hab : a ≤ b := (Nat.le_div_iff_mul_le ha).mpr (by
    change r^10 * r^10 ≤ l
    rw [← pow_add]; exact hl)
  have hb : 1 ≤ b := ha.trans_le hab
  have hD : 3 * D ≤ a := depth hr
  have hba : b * a ≤ l := Nat.div_mul_le_self l a
  refine ⟨hab, pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show D ≤ a by omega), ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      ((Nat.mul_le_mul_left b (show 3 ≤ a by unfold D at hD; omega)).trans hba)
  · rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    change b * (2*D) + D ≤ l
    calc
      _ ≤ b * (2*D) + b * D := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hb) _
      _ = b * (3 * D) := by ring
      _ ≤ b * a := Nat.mul_le_mul_left b hD
      _ ≤ _ := hba

lemma setup_save {l r : ℕ} (hr : 16 ≤ r) (hl : l ≤ 2^(r+1)) :
    4 * (l^(r^5))^4 ≤ 2^(2*r^8+1) := by
  have hr₁ : 1 ≤ r := by omega
  have hr₂ : (r+1)*4 ≤ r^3 := by
    have h : 16 ≤ r^2 := hr.trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ]
    have := Nat.mul_le_mul_right r h
    omega
  have h₁ : (r+1) * r^5 * 4 ≤ r^8 := by
    rw [show (8:ℕ) = 3+5 by rfl, pow_add, mul_right_comm]
    exact Nat.mul_le_mul_right _ hr₂
  have h₂ : 1 ≤ r^8 := one_le_pow₀ hr₁
  calc
    _ ≤ 2^2 * (((2:ℕ)^(r+1))^(r^5))^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hl _) _)
    _ = 2^(2 + (r+1)*r^5*4) := by rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc]
    _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)

lemma setup_lower {l r : ℕ} (hr : 16 ≤ r) (hab : r^10 ≤ l / r^10) :
    l * r * r^10 ≤ r^50 * (l / r^10) := by
  let b := l / r^10
  have hr₁ : 1 ≤ r := by omega
  have ha : 0 < r^10 := pow_pos hr₁ _
  have hb : 1 ≤ b := ha.trans_le hab
  have h₁ : l ≤ 2 * b * r^10 := by
    have h := Nat.lt_div_mul_add (a := l) ha
    have h' : r^10 ≤ b * r^10 := Nat.le_mul_of_pos_left _ hb
    change l < b * r^10 + r^10 at h
    rw [mul_assoc]
    omega
  calc
    _ ≤ 2 * b * r^10 * r * r^10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ = 2 * r^21 * b := by ring
    _ ≤ r * r^21 * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ r))
    _ = r^22 * b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hr₁ (by decide : 22 ≤ 50))

open Filter in
lemma scales_eventually (c : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 16 ≤ R N ∧ c ≤ (R N:ℝ) ∧ R N ^ 20 ≤ L N := by
  obtain ⟨m,hm⟩ := exists_nat_gt c
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 20 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine ⟨2^(2^(16 + m + k)), fun N hN => ?_⟩
  have hl : 2^(16 + m + k) ≤ L N := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hr : 16 + m + k ≤ R N := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have h₁ : (R N:ℝ)^20 < 2^(R N) :=
    (div_lt_one (by positivity)).mp (hk (R N) (by omega))
  have h₂ : R N^20 < 2^(R N) := by exact_mod_cast h₁
  exact ⟨by omega, hm.le.trans (by exact_mod_cast (by omega : m ≤ R N)),
    h₂.le.trans (Nat.pow_log_le_self 2 (by exact ne_of_gt (lt_of_lt_of_le (by positivity) hl)))⟩

end
end Dg03.Brun
