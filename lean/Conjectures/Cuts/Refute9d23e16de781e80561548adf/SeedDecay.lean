import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTargets
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.FrequencyBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace P61.Base.SeedDecay
noncomputable section

open Real

variable {H C X t m γ τ : ℝ}

theorem order_bound {s : ℝ} (hH : 0 < H) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (ht : H * s ^ 2 * exp 1 ≤ t)
    (h : ∀ n : ℕ, X * t ^ n ≤ C * H ^ n * (n.factorial : ℝ) ^ 2) :
    X ≤ C * exp 1 * exp (-s) := by
  let n := ⌊s⌋₊
  have hn : (n : ℝ) ≤ s := Nat.floor_le hs
  have hnext : s ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hd : H * (n : ℝ) ^ 2 * exp 1 ≤ t := by
    refine le_trans ?_ ht
    gcongr
  have htpos : 0 < t ^ n := by
    by_cases hz : n = 0
    · simp [hz]
    have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact pow_pos (lt_of_lt_of_le (by positivity) hd) _
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have he : exp (n : ℝ) = exp 1 ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  have hx : X * exp (n : ℝ) ≤ C := by
    apply le_of_mul_le_mul_right _ htpos
    calc
      _ = X * t ^ n * exp (n : ℝ) := by ring
      _ ≤ C * H ^ n * (n.factorial : ℝ) ^ 2 * exp (n : ℝ) :=
        mul_le_mul_of_nonneg_right (h n) (exp_pos _).le
      _ ≤ C * H ^ n * ((n : ℝ) ^ n) ^ 2 * exp (n : ℝ) := by gcongr
      _ = C * (H * (n : ℝ) ^ 2 * exp 1) ^ n := by
        rw [he, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
        ring
      _ ≤ C * t ^ n := by gcongr
  calc
    X = X * exp (n : ℝ) * exp (-(n : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ C * exp (-(n : ℝ)) := mul_le_mul_of_nonneg_right hx (exp_pos _).le
    _ ≤ C * exp 1 * exp (-s) := by
      rw [mul_assoc C, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC

theorem of_div (hH : 0 < H) (ht : 0 < t) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, X ≤ C * H ^ n * (n.factorial : ℝ) ^ 2 / t ^ n) :
    X ≤ C * exp 1 * exp (-((2 * √H)⁻¹ * √t)) := by
  refine order_bound hH hC (by positivity) ?_ (fun n => (le_div_iff₀ (pow_pos ht n)).mp (h n))
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hH.le, Real.sq_sqrt ht.le]
  have he : exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc
    _ = t / 4 * exp 1 := by field_simp; ring
    _ ≤ t / 4 * 4 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = t := by ring

theorem fourier_bound (hH : 0 < H) (hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, X * (2 * π * m) ^ n ≤ C * H ^ n * (n.factorial : ℝ) ^ 2) :
    X ≤ C * exp 1 * exp (-((√H)⁻¹ * √m)) := by
  refine order_bound hH hC (by positivity) ?_ h
  rw [mul_pow, inv_pow, Real.sq_sqrt hH.le, Real.sq_sqrt hm, ← mul_assoc,
    mul_inv_cancel₀ hH.ne', one_mul, mul_comm m]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]) hm

def loss (γ : ℝ) (p : ℕ) : ℝ := ((2 * p).factorial : ℝ) / γ ^ (2 * p)

theorem polynomial_bound (hγ : 0 < γ) (hm : 0 ≤ m) (p : ℕ) :
    m ^ p ≤ loss γ p * exp (γ * √m) := by
  have h := Real.pow_div_factorial_le_exp (γ * √m) (by positivity) (2 * p)
  have hp : 0 < ((2 * p).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hp, mul_pow, pow_mul (√m), Real.sq_sqrt hm] at h
  rw [loss, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using h

theorem absorb (hγ : 0 < γ) (hm : 0 ≤ m) (p : ℕ) :
    m ^ p * exp (-(γ * √m)) ≤ loss (γ / 2) p * exp (-(γ / 2 * √m)) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (polynomial_bound (half_pos hγ) hm p) (exp_pos _).le) ?_
  rw [mul_assoc, ← Real.exp_add, show γ / 2 * √m + -(γ * √m) = -(γ / 2 * √m) by ring]

variable {B : Base} {K M : ℕ} {i : ℕ × ℤ}

private theorem mass_lower (B : Base) (hi : i.2 ≠ 0) :
    1 ≤ B.mass i ∧ (i.1 ≠ 0 → B.α ≤ B.mass i) := by
  have hk : 1 ≤ |(i.2 : ℝ)| := by
    have hz : (1 : ℤ) ≤ |i.2| := Int.add_one_le_of_lt (abs_pos.mpr hi)
    exact_mod_cast hz
  have ha : 1 ≤ B.α := by linarith [B.alpha_ge]
  rw [B.mass_eq]
  have hpow : 1 ≤ B.α ^ i.1 := one_le_pow₀ ha
  refine ⟨one_le_mul_of_one_le_of_one_le hpow hk, fun hj => ?_⟩
  have hle : B.α ^ 1 ≤ B.α ^ i.1 :=
    pow_le_pow_right₀ ha (Nat.pos_of_ne_zero hj)
  rw [pow_one] at hle
  exact hle.trans (le_mul_of_one_le_right (zero_le_one.trans hpow) hk)

theorem prefactor (B : Base) (hi : i.2 ≠ 0) (K : ℕ) :
    (if i.1 = 0 then B.α⁻¹ ^ K else 1) * (1 + B.mass i) ≤
      2 * B.α⁻¹ ^ K * B.mass i ^ (K+1) := by
  obtain ⟨hm, hj⟩ := mass_lower B hi
  have hm' : 0 ≤ B.mass i := zero_le_one.trans hm
  have hr := B.r_pos
  have ha : (if i.1 = 0 then B.α⁻¹ ^ K else 1) ≤ B.α⁻¹ ^ K * B.mass i ^ K := by
    split
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
    next h =>
      rw [← mul_pow]
      exact one_le_pow₀ ((one_le_inv_mul₀ B.alpha_pos).mpr (hj h))
  calc
    _ ≤ B.α⁻¹ ^ K * B.mass i ^ K * (2 * B.mass i) :=
      mul_le_mul ha (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

def constant (C H : ℝ) (K : ℕ) : ℝ :=
  2 * C * exp 1 * loss ((√H)⁻¹ / 2) (K+1)

theorem constant_nonneg (hC : 0 ≤ C) (hH : 0 < H) (K : ℕ) :
    0 ≤ constant C H K := by
  unfold constant loss
  positivity

def Moments (B : Base) (H C : ℝ) (K : ℕ) (i : ℕ × ℤ) (X : ℝ) : Prop :=
  ∀ n : ℕ, X * (2 * π * B.mass i) ^ n ≤
    C * ((if i.1 = 0 then B.α⁻¹ ^ K else 1) * (1 + B.mass i)) *
      H ^ n * (n.factorial : ℝ) ^ 2

theorem decay (hH : 0 < H) (hC : 0 ≤ C) (hi : i.2 ≠ 0)
    (h : Moments B H C K i X) :
    X ≤ constant C H K * B.α⁻¹ ^ K * exp (-((√H)⁻¹ / 2 * √(B.mass i))) := by
  have hr := B.r_pos
  have hm : 0 ≤ B.mass i := abs_nonneg _
  have hc : 0 ≤ C * ((if i.1 = 0 then B.α⁻¹ ^ K else 1) * (1 + B.mass i)) := by
    split <;> positivity
  refine le_trans (fourier_bound hH hm hc h) ?_
  calc
    _ ≤ C * (2 * B.α⁻¹ ^ K * B.mass i ^ (K+1)) * exp 1 *
        exp (-((√H)⁻¹ * √(B.mass i))) := by
          have hb := prefactor B hi K
          gcongr
    _ = 2 * C * exp 1 * B.α⁻¹ ^ K *
        (B.mass i ^ (K+1) * exp (-((√H)⁻¹ * √(B.mass i)))) := by ring
    _ ≤ 2 * C * exp 1 * B.α⁻¹ ^ K *
        (loss ((√H)⁻¹ / 2) (K+1) * exp (-((√H)⁻¹ / 2 * √(B.mass i)))) :=
      mul_le_mul_of_nonneg_left (absorb (by positivity) hm (K+1)) (by positivity)
    _ = _ := by unfold constant; ring

def weight (B : Base) (τ : ℝ) (i : ℕ × ℤ) := exp (τ * √(B.mass i))

theorem one_le_weight (B : Base) (hτ : 0 ≤ τ) (i : ℕ × ℤ) :
    1 ≤ weight B τ i :=
  Real.one_le_exp (by positivity)

theorem weighted (hC : 0 ≤ C) (hτ : τ ≤ γ)
    (h : X ≤ C * exp (-(γ * √(B.mass i)))) :
    X * weight B τ i ≤ C := by
  unfold weight
  refine le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le) ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_of_le_one_right hC
  apply Real.exp_le_one_iff.mpr
  linarith [mul_le_mul_of_nonneg_right hτ (Real.sqrt_nonneg (B.mass i))]

theorem radius_bound (B : Base) (hMK : M ≤ K)
    (hb : 3 * C * B.α⁻¹ ^ (K - M) ≤ 1) :
    C * B.α⁻¹ ^ K ≤ B.α⁻¹ ^ M / 3 := by
  have hp := mul_le_mul_of_nonneg_right hb (pow_nonneg B.r_pos.le M)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hMK, one_mul] at hp
  linarith

theorem initial {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {L : ℕ} {E : Finset (ℕ × ℤ)}
    (hH : 0 < H) (hC : 0 ≤ C) (hτ : τ ≤ (√H)⁻¹ / 2) (hMK : M ≤ K)
    (hb : 3 * constant C H K * B.α⁻¹ ^ (K - M) ≤ 1)
    (hi : ∀ i ∈ E, i.2 ≠ 0)
    (h : ∀ i ∈ E, Moments B H C K i ‖B.blockCoeff v p 0 L i‖) :
    ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ * weight B τ i ≤ B.α⁻¹ ^ M / 3 := by
  intro i hie
  have hc := mul_nonneg (constant_nonneg hC hH K) (pow_nonneg B.r_pos.le K)
  exact (weighted hc hτ (decay hH hC (hi i hie) (h i hie))).trans (radius_bound B hMK hb)

end
end P61.Base.SeedDecay
