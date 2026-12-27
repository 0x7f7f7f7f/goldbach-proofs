import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupPrefix27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedDecay

open Real MeasureTheory Finset

namespace P61.Base.Packet
noncomputable section

variable (B : Base) (τ : ℝ)

def scale (i : ℕ × ℤ) : ℝ := τ * √(B.mass i) / 128
def interior (i : ℕ × ℤ) : ℕ := ⌊scale B τ i / log B.α⌋₊
def weight (i : ℕ × ℤ) : ℝ := exp (τ * √(B.mass i))

def gap (t i : ℕ × ℤ) (k : ℕ) : ℝ := |B.lam t - (-B.q) ^ k * B.lam i|
def decay (t i : ℕ × ℤ) (k : ℕ) : ℝ := exp (-(33 / 32 * τ * √(gap B t i k)))

def gain (i : ℕ × ℤ) (k : ℕ) : ℝ :=
  if k = 0 then B.q ^ interior B τ i / 2 else 1

def reserve (i : ℕ × ℤ) : ℝ := exp (-(scale B τ i / (4 * log B.α)))
def transfer : ℝ := 1 + SeedDecay.loss (τ / 32) 1

variable {B τ} {i t : ℕ × ℤ} {k : ℕ}

theorem weight_one (B : Base) (hτ : 0 ≤ τ) (i : ℕ × ℤ) : 1 ≤ weight B τ i :=
  one_le_exp (by positivity)

theorem transfer_pos (τ : ℝ) : 0 < transfer τ := by
  unfold transfer SeedDecay.loss
  norm_num
  positivity

private theorem log_alpha (B : Base) : 1 ≤ log B.α := by
  rw [← exp_le_exp, exp_log B.alpha_pos]
  linarith [exp_one_lt_d9, B.alpha_ge]

theorem gain_zero (B : Base) (τ : ℝ) (i : ℕ × ℤ) : gain B τ i 0 ≤ reserve B τ i := by
  have hq : B.q ≤ exp (-(1 / 4)) := by linarith [B.hq₂, add_one_le_exp (-(1/4))]
  have hhalf : (1 : ℝ) / 2 ≤ exp (-(1 / 4)) := by linarith [add_one_le_exp (-(1/4))]
  have hround : scale B τ i / log B.α < (interior B τ i : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  simp only [gain, ite_true, reserve]
  calc
    _ = B.q ^ interior B τ i * (1 / 2) := by ring
    _ ≤ exp (-(1 / 4)) ^ interior B τ i * exp (-(1 / 4)) :=
      mul_le_mul (pow_le_pow_left₀ B.q_pos.le hq _) hhalf (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      rw [show scale B τ i / (4 * log B.α) = (scale B τ i / log B.α) / 4 by ring]
      linarith

theorem mass_gap (B : Base) (t i : ℕ × ℤ) (k : ℕ) :
    B.mass t ≤ B.q ^ k * B.mass i + gap B t i k := by
  have h := abs_add_le ((-B.q)^k * B.lam i) (B.lam t - (-B.q)^k * B.lam i)
  rw [add_sub_cancel, abs_mul, abs_pow, abs_neg, abs_of_pos B.q_pos] at h
  exact h

private theorem sqrt_mass_gap (B : Base) (t i : ℕ × ℤ) (k : ℕ) :
    √(B.mass t) ≤ (if k = 0 then 1 else 7 / 8) * √(B.mass i) + √(gap B t i k) := by
  let c : ℝ := if k = 0 then 1 else 7 / 8
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have hc' : B.q ^ k ≤ c ^ 2 := by
    unfold c
    split
    · subst k
      norm_num
    · have hk : 1 ≤ k := by omega
      have h := pow_le_pow_of_le_one B.q_pos.le B.q_lt_one.le hk
      rw [pow_one] at h
      linarith [B.hq₂]
  have hm : 0 ≤ B.mass i := abs_nonneg _
  have hd : 0 ≤ gap B t i k := abs_nonneg _
  change _ ≤ c * _ + _
  rw [sqrt_le_left (by positivity)]
  refine (mass_gap B t i k).trans ?_
  rw [add_sq, mul_pow, sq_sqrt hm, sq_sqrt hd]
  linarith [mul_le_mul_of_nonneg_right hc' hm,
    show 0 ≤ 2 * (c * √(B.mass i)) * √(gap B t i k) by positivity]

private theorem mass_loss (hτ : 0 < τ) (hi : B.Valid i) (t : ℕ × ℤ) (k : ℕ) :
    B.mass t ≤ transfer τ * B.mass i * exp (τ / 32 * √(gap B t i k)) := by
  have hm := B.one_le_mass hi
  have hd : 0 ≤ gap B t i k := abs_nonneg _
  have h₀ := SeedDecay.polynomial_bound (show 0 < τ / 32 by positivity) hd 1
  rw [pow_one] at h₀
  have he : 1 ≤ exp (τ / 32 * √(gap B t i k)) := one_le_exp (by positivity)
  have hq : B.q ^ k ≤ 1 := pow_le_one₀ B.q_pos.le B.q_lt_one.le
  refine (mass_gap B t i k).trans ?_
  rw [transfer, add_mul, one_mul, add_mul]
  refine add_le_add ?_ (h₀.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by unfold SeedDecay.loss; positivity) hm) (exp_pos _).le))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hq.trans he) (zero_le_one.trans hm)

private theorem exponent_gap (hτ : 0 < τ) (B : Base) (t i : ℕ × ℤ) (k : ℕ) :
    τ / 32 * √(gap B t i k) - 33 / 32 * τ * √(gap B t i k) + τ * √(B.mass t) +
      (if k = 0 then -(scale B τ i / (4 * log B.α)) else 0) ≤
        τ * √(B.mass i) - scale B τ i / (4 * log B.α) := by
  have hs := mul_le_mul_of_nonneg_left (sqrt_mass_gap B t i k) hτ.le
  split <;> rename_i hk
  · subst k
    simp only [ite_true] at hs
    linarith
  · simp only [hk, ite_false] at hs
    have hlog := log_alpha B
    have hscale : scale B τ i / (4 * log B.α) ≤ scale B τ i :=
      div_le_self (by unfold scale; positivity) (by linarith)
    unfold scale at *
    linarith [show 0 ≤ τ * √(B.mass i) by positivity]

theorem transport (hτ : 0 < τ) (hi : B.Valid i) (t : ℕ × ℤ) (k : ℕ) :
    B.mass t * decay B τ t i k * gain B τ i k * weight B τ t ≤
      transfer τ * B.mass i * weight B τ i * reserve B τ i := by
  have hg : gain B τ i k ≤
      exp (if k = 0 then -(scale B τ i / (4 * log B.α)) else 0) := by
    split
    · subst k
      exact gain_zero B τ i
    · simp [gain, *]
  have hd : 0 ≤ B.mass t := abs_nonneg _
  have hp := transfer_pos τ
  have hm : 0 ≤ B.mass i := abs_nonneg _
  have hq := B.q_pos
  have hgn : 0 ≤ gain B τ i k := by unfold gain; split <;> positivity
  unfold decay weight reserve
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mass_loss hτ hi t k) (exp_pos _).le)
      hg hgn (by positivity)) (exp_pos _).le).trans ?_
  simp only [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm) hp.le
  linarith only [exponent_gap hτ B t i k]

theorem allocate (hτ : 0 < τ) (hi : B.Valid i) {G U : ℝ} (hU : 0 ≤ U)
    (hG : B.mass i ^ 5 * G ≤ U * exp (√(scale B τ i) / 4)) :
    B.mass i ^ 3 * G * reserve B τ i ≤
      U * exp (log B.α / 16) * (B.mass i)⁻¹ ^ 2 := by
  have hm := zero_lt_one.trans_le (B.one_le_mass hi)
  have hA : 0 < log B.α := zero_lt_one.trans_le (log_alpha B)
  have hσ : 0 ≤ scale B τ i := by unfold scale; positivity
  have hex : √(scale B τ i) / 4 + -(scale B τ i / (4 * log B.α)) ≤ log B.α / 16 := by
    have h := sq_nonneg (2 * √(scale B τ i) - log B.α)
    rw [sub_sq, mul_pow, sq_sqrt hσ] at h
    field_simp
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = B.mass i ^ 5 * G * reserve B τ i := by ring
    _ ≤ U * exp (√(scale B τ i) / 4) * reserve B τ i :=
      mul_le_mul_of_nonneg_right hG (exp_pos _).le
    _ ≤ _ := by
      rw [reserve, mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hU

def lossFactor (B : Base) (τ R U : ℝ) : ℝ :=
  R * transfer τ * U * exp (log B.α / 16)

theorem pay_source (hτ : 0 < τ) (hi : B.Valid i) {G U R : ℝ} {a : ℂ}
    (hU : 0 ≤ U) (hg : 0 ≤ G)
    (hG : B.mass i ^ 5 * G ≤ U * exp (√(scale B τ i) / 4))
    (ha : ‖a‖ * weight B τ i ≤ R) (t : ℕ × ℤ) (k : ℕ) :
    ‖a‖ * B.mass i ^ 2 * G * (B.mass t * decay B τ t i k * gain B τ i k * weight B τ t) ≤
      lossFactor B τ R U * (B.mass i)⁻¹ ^ 2 := by
  have hR : 0 ≤ R := (mul_nonneg (norm_nonneg _) (exp_pos _).le).trans ha
  have ht := transfer_pos τ
  have hm : 0 ≤ B.mass i := abs_nonneg _
  calc
    _ ≤ ‖a‖ * B.mass i ^ 2 * G * (transfer τ * B.mass i * weight B τ i * reserve B τ i) :=
      mul_le_mul_of_nonneg_left (transport hτ hi t k) (by positivity)
    _ = (‖a‖ * weight B τ i) * transfer τ * (B.mass i ^ 3 * G * reserve B τ i) := by ring
    _ ≤ R * transfer τ * (U * exp (log B.α / 16) * (B.mass i)⁻¹ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha ht.le) (allocate hτ hi hU hG)
        (by unfold reserve; positivity) (by positivity)
    _ = _ := by unfold lossFactor; ring

def frequency (B : Base) (t i : ℕ × ℤ) (k : ℕ) : ℝ :=
  B.lam i / B.q + B.lam t * ((-B.q) ^ (k+1))⁻¹

theorem frequency_abs (B : Base) (t i : ℕ × ℤ) (k : ℕ) :
    |frequency B t i k| = gap B t i k / B.q ^ (k+1) := by
  have he : frequency B t i k =
      (B.lam t - (-B.q) ^ k * B.lam i) / (-B.q) ^ (k+1) := by
    have hu : (-B.q) ^ k * B.lam i / (-B.q) ^ (k+1) = B.lam i / -B.q := by
      rw [pow_succ, mul_div_mul_left _ _ (pow_ne_zero k (neg_ne_zero.mpr B.q_pos.ne'))]
    rw [frequency, ← div_eq_mul_inv, sub_div, hu, div_neg, sub_neg_eq_add, add_comm]
  rw [he, abs_div, abs_pow, abs_neg, abs_of_pos B.q_pos]
  rfl

def width (B : Base) (τ : ℝ) (k : ℕ) : ℝ := (7 * π / τ ^ 2) / B.q ^ (k+1)
def fourierLoss : ℝ := 1 / (1 - (63 / 64 : ℝ) ^ 2)

theorem decay_le (hτ : 0 < τ) (B : Base) (t i : ℕ × ℤ) (k : ℕ) :
    exp (-(2 * (63 / 64) * √(2 * π * |frequency B t i k| / width B τ k))) ≤
      decay B τ t i k := by
  have hp := Real.pi_pos
  have hq := B.q_pos
  have hd : 0 ≤ gap B t i k := abs_nonneg _
  rw [decay, exp_le_exp, neg_le_neg_iff, frequency_abs, width]
  rw [show 2 * π * (gap B t i k / B.q ^ (k+1)) / (7 * π / τ ^ 2 / B.q ^ (k+1)) =
    2 * τ ^ 2 * gap B t i k / 7 by field_simp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (2 * _), sq_sqrt hd, sq_sqrt (by positivity)]
  nlinarith only [show 0 ≤ τ ^ 2 * gap B t i k by positivity]

def modulated (B : Base) (g : ℝ → ℂ) (i : ℕ × ℤ) (y : ℝ) : ℂ :=
  g y * e (B.lam i / B.q * y)
def scaled (B : Base) (τ : ℝ) (target : ℕ × ℤ → ℂ) (g : ℕ × ℤ → ℝ → ℂ)
    (i : ℕ × ℤ) (y : ℝ) : ℂ :=
  target i / B.firstFactor (interior B τ i) i * modulated B (g i) i y

def amplitude (D : B.BlockKernel) (g : ℝ → ℂ) (u : Word k) (b : Bool)
    (j d : ℕ) (t : ℕ × ℤ) (y : ℝ) : ℂ :=
  g y * ((D.prefixWeight (List.ofFn u) b y : ℂ) *
    (D.response k j d t y - center D k j d t))

theorem atom_modulated (D : B.BlockKernel) (τ : ℝ) (target : ℕ × ℤ → ℂ)
    (g : ℕ × ℤ → ℝ → ℂ) (t i : ℕ × ℤ) (u : Word k) (b : Bool) (d : ℕ) (y : ℝ) :
    atom D (scaled B τ target g i) u b (interior B τ i) d t y =
      target i / B.firstFactor (interior B τ i) i *
        (amplitude D (g i) u b (interior B τ i) d t y * e (frequency B t i k * y)) := by
  rw [atom, scaled, modulated, amplitude, frequency, add_mul, e_add, osc]
  ring

end
end P61.Base.Packet
