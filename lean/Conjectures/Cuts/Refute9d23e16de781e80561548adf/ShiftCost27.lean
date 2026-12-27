import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftAssemble27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedDecay

open Real

namespace P61.Base.ShiftHat
noncomputable section

variable {m τ C : ℝ}

private theorem log_cube (hm : 1 ≤ m) :
    log (2+m)^3 ≤ 768 * √(√m) := by
  have hn : 0 ≤ m := zero_le_one.trans hm
  have hp : 0 < 2+m := by linarith
  have hl : 0 ≤ log (2+m) := log_nonneg (by linarith)
  have hx : exp (log (2+m)/4) ≤ 2 * √(√m) := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (by positivity)
    rw [← exp_nat_mul, show (↑(4:ℕ):ℝ) * (log (2+m)/4) = log (2+m) by push_cast; ring,
      exp_log hp, mul_pow, show (4:ℕ) = 2 * 2 by decide,
      pow_mul (√(√m)), sq_sqrt (sqrt_nonneg _), sq_sqrt hn]
    norm_num
    linarith
  have hv := Real.pow_div_factorial_le_exp (log (2+m)/4) (by positivity) 3
  norm_num [Nat.factorial] at hv
  linarith only [hv, hx]

private def cubicRate (τ : ℝ) := √(τ/128) / 3072

private theorem log_envelope (hτ : 0 < τ) (hm : 1 ≤ m) :
    5 * log m + 4 * log (2+m)^2 ≤
      9 * (9 / cubicRate τ)^2 + √(τ * √m / 128) / 4 := by
  let l := log (2+m)
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hl : 1 ≤ l := by
    unfold l
    rw [← exp_le_exp, exp_log (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hl' : log m ≤ l := log_le_log hp (by linarith)
  have hc : 0 < cubicRate τ := by unfold cubicRate; positivity
  have hx : cubicRate τ * l^3 ≤ √(τ * √m / 128) / 4 := by
    refine (mul_le_mul_of_nonneg_left (log_cube hm) hc.le).trans_eq ?_
    rw [show τ * √m / 128 = τ/128 * √m by ring, sqrt_mul (by positivity)]
    unfold cubicRate
    ring
  change 5 * log m + 4 * l^2 ≤ _
  refine le_trans (b := 9 * l^2) (by nlinarith only [hl, hl']) ?_
  by_cases h : l ≤ 9 / cubicRate τ
  · have h₀ : 0 ≤ l := zero_le_one.trans hl
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · have hb := (div_le_iff₀ hc).mp (le_of_not_ge h)
    have h₁ : 9 * l^2 ≤ cubicRate τ * l^3 := by
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg l)]
    exact le_add_of_nonneg_of_le (by positivity) (h₁.trans hx)

theorem uniform_cost (hτ : 0 < τ) (hC : 0 ≤ C) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ m : ℝ, 1 ≤ m →
      m ^ 5 * (2 * exp (4 * log (2+m)^2) * C) ≤ U * exp (√(τ * √m / 128) / 4) := by
  let A := 9 * (9 / cubicRate τ)^2
  refine ⟨max 1 (2 * C * exp A), le_max_left _ _, fun m hm => ?_⟩
  have hp : 0 < m := zero_lt_one.trans_le hm
  have he : exp (5 * log m) = m^5 := by
    simpa only [Nat.cast_ofNat, exp_log hp] using exp_nat_mul (log m) 5
  calc
    _ = 2 * C * exp (5 * log m + 4 * log (2+m)^2) := by rw [exp_add, he]; ring
    _ ≤ 2 * C * exp (A + √(τ * √m / 128) / 4) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (log_envelope hτ hm)) (by positivity)
    _ ≤ _ := by
      rw [exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

theorem cost_envelope (hτ : 0 < τ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ (B : Base) (i : ℕ × ℤ), B.Valid i →
      B.mass i ^ 5 * (cost B i * bumpCost) ≤ U * exp (√(τ * √(B.mass i) / 128) / 4) := by
  have hc : 0 ≤ bumpCost :=
    div_nonneg (by norm_num) (Seed.raw_integral (by norm_num : (0:ℝ) < 1/10)).le
  obtain ⟨U, hu, he⟩ := uniform_cost hτ hc
  refine ⟨U, hu, fun B i hi => ?_⟩
  have hm := B.one_le_mass hi
  have ha : 1 ≤ log B.α := by
    rw [← exp_le_exp, exp_log B.alpha_pos]
    linarith [Real.exp_one_lt_d9, B.alpha_ge]
  have hm' := zero_le_one.trans hm
  refine le_trans ?_ (he _ hm)
  unfold cost
  gcongr
  exact div_le_self (by positivity) ha

def phaseThreshold (τ : ℝ) := (4 * SeedDecay.loss (τ/256) 1)^2

private theorem rounded (B : Base) (s : ℝ) :
    exp (s/2) * √B.α ≤ B.α ^ (⌊s / log B.α⌋₊ + 1) := by
  have ha : 0 < log B.α := log_pos (by linarith [B.alpha_ge])
  have hn := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / log B.α))
  have h₀ : 0 ≤ (⌊s / log B.α⌋₊ : ℝ) * log B.α := by positivity
  have hp := B.alpha_pos
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne'
    (by positivity), log_exp, log_sqrt hp.le, log_pow, Nat.cast_add, Nat.cast_one]
  linarith only [h₀, hn]

theorem last_phase (hτ : 0 < τ) (B : Base) (hB : phaseThreshold τ ≤ B.α) (i : ℕ × ℤ) :
    |B.mu i| * B.α⁻¹ ^ (⌊(τ * √(B.mass i) / 128) / log B.α⌋₊ + 1) ≤ 1/4 := by
  let s := τ * √(B.mass i) / 128
  have hm : 0 ≤ B.mass i := abs_nonneg _
  have h := SeedDecay.polynomial_bound (show 0 < τ/256 by positivity) hm 1
  rw [pow_one, show τ / 256 * √(B.mass i) = s/2 by unfold s; ring] at h
  have h₁ : 4 * SeedDecay.loss (τ/256) 1 ≤ √B.α := by
    exact le_of_sq_le_sq (hB.trans_eq (sq_sqrt B.alpha_pos.le).symm) (sqrt_nonneg _)
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos B.alpha_pos _) (by norm_num),
    one_mul]
  calc
    _ ≤ SeedDecay.loss (τ/256) 1 * exp (s/2) * 4 :=
      mul_le_mul_of_nonneg_right ((B.abs_mu_le_mass i).trans h) (by norm_num)
    _ = exp (s/2) * (4 * SeedDecay.loss (τ/256) 1) := by ring
    _ ≤ exp (s/2) * √B.α := mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
    _ ≤ _ := rounded B s

end
end P61.Base.ShiftHat
