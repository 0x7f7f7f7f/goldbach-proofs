import Mathlib

namespace TLS01
open Complex
noncomputable section

def chart (m i j k : ℕ) : ℝ :=
  if i = 0 then
    if k = j + 1 ∨ (j = 1 ∧ k = m) then 1/2 else 0
  else if i = 1 ∧ k = m then
    if j = i + 1 ∨ k = j + 1 then 0 else -(1/2)
  else if j = i + 1 then
    if k = j + 1 then 0 else 1/2
  else if k = j + 1 then 1/2 else 0

theorem bound (m i j k : ℕ) : |chart m i j k| ≤ 1/2 := by
  unfold chart
  split_ifs <;> norm_num

def spin (t i : ℕ) : ℂ :=
  ⟨1/2, if (i + (if i < t then 0 else 1)) % 2 = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩

@[simp] theorem spin_re (t i : ℕ) : (spin t i).re = 1/2 := rfl

@[simp] theorem spin_norm (t i : ℕ) : ‖spin t i‖ = 1 := by
  have he : ‖spin t i‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [spin]
    split_ifs <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg (spin t i)]

theorem next_spin {t i j : ℕ} (hi : j ≠ t) (hj : j = i+1) :
    (spin t j).im = -(spin t i).im := by
  simp only [spin]
  split_ifs <;> first | omega | ring

theorem wrap_spin {m t : ℕ} (ho : m % 2 = 1) (ht : 1 < t) (hle : t ≤ m) :
    (spin t m).im = -(spin t 1).im := by
  simp only [spin, if_pos ht, if_neg (not_lt.mpr hle)]
  split_ifs <;> first | contradiction | omega | ring

def up (m t i j : ℕ) : ℂ :=
  if i = 0 then 1 else if j = i + 1 then spin t i else
  if i = 1 ∧ j = m then star (spin t m) else I

@[simp] theorem up_norm (m t i j : ℕ) : ‖up m t i j‖ = 1 := by
  unfold up
  split_ifs <;> simp

def witness (m t i j : ℕ) : ℂ :=
  if i < j then up m t i j else if j < i then star (up m t j i) else 0

theorem herm (m t i j : ℕ) (h : i ≠ j) :
    witness m t j i = star (witness m t i j) ∧ ‖witness m t i j‖ = 1 := by
  rcases lt_or_gt_of_ne h with h|h <;> simp [witness,h,h.not_gt]

theorem origin {m t j k : ℕ} (hj : 0 < j) :
    (up m t 0 j * up m t j k * star (up m t 0 k)).re = chart m 0 j k := by
  simp only [up, chart, if_pos rfl, if_neg hj.ne', one_mul, star_one, mul_one]
  split_ifs <;> first | solve | simp | omega

theorem realizable {m t i j k : ℕ} (hm : 5 ≤ m) (ho : m % 2 = 1)
    (ht : 1 ≤ t) (hle : t ≤ m) (hi : i ≠ t) (hj : j ≠ t) (hkt : k ≠ t) (hk : k ≤ m)
    (hij : i < j) (hjk : j < k) :
    (witness m t i j * witness m t j k * witness m t k i).re = chart m i j k := by
  have hik := hij.trans hjk
  simp only [witness, if_pos hij, if_pos hjk, if_neg hik.not_gt, if_pos hik]
  by_cases hi0 : i = 0
  · subst i
    exact origin hij
  have hj0 : j ≠ 0 := by omega
  have ha : ¬(i = 1 ∧ j = m) := by omega
  have hb : ¬(j = 1 ∧ k = m) := by omega
  have hc : k ≠ i+1 := by omega
  simp only [up, chart, if_neg hi0, if_neg hj0, if_neg ha, if_neg hb, if_neg hc]
  by_cases hw : i = 1 ∧ k = m
  · simp only [if_pos hw, star_star]
    by_cases hl : j = i + 1
    · have hn : k ≠ j+1 := by omega
      have h : (spin t m).im = -(spin t i).im := by
        rw [hw.1]
        exact wrap_spin ho (by omega) hle
      simp only [if_pos hl, if_neg hn, if_pos (Or.inl hl : j = i+1 ∨ k = j+1)]
      simp [Complex.mul_re, Complex.mul_im, h] <;> ring
    by_cases hr : k = j+1
    · have h : (spin t m).im = -(spin t j).im := next_spin (by omega) (by omega)
      simp only [if_neg hl, if_pos hr, if_pos (Or.inr hr : j = i+1 ∨ k = j+1)]
      simp [Complex.mul_re, Complex.mul_im, h] <;> ring
    simp [hl, hr, Complex.mul_re, Complex.mul_im] <;> ring
  simp only [if_neg hw]
  by_cases hl : j = i+1
  · by_cases hr : k = j+1
    · have h := next_spin hj hl
      simp only [if_pos hl, if_pos hr]
      simp [Complex.mul_re, Complex.mul_im, h] <;> ring
    simp only [if_pos hl, if_neg hr]
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  simp only [if_neg hl]
  split_ifs <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

end
end TLS01
