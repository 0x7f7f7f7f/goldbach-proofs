import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

namespace P61

def IsPisot (θ : ℝ) : Prop :=
  1 < θ ∧ IsIntegral ℤ θ ∧
    ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1

structure Base where
  a : ℕ
  b : ℕ
  α : ℝ
  q : ℝ
  pell : a ^ 2 = 2 * b ^ 2 + 1
  ha : 100 ≤ a
  hb : 1 < b
  hq₁ : 0.70 ≤ q
  hq₂ : q ≤ 0.72
  hα : α = (a : ℝ) + q
  hmul : α * q = (b : ℝ)

private theorem pell_large (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ 1 < b ∧ a ^ 2 = 2 * b ^ 2 + 1 := by
  induction N with
  | zero => exact ⟨3, 2, by decide, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨a, b, ha, hb, hp⟩ := ih
    refine ⟨3 * a + 4 * b, 2 * a + 3 * b, by omega, by omega, ?_⟩
    nlinarith

private theorem exists_q (a b : ℕ) (ha : 100 ≤ a)
    (hp : a ^ 2 = 2 * b ^ 2 + 1) :
    ∃ q : ℝ, 0.70 ≤ q ∧ q ≤ 0.72 ∧ ((a : ℝ) + q) * q = b := by
  have ha' : (100 : ℝ) ≤ a := by exact_mod_cast ha
  have hp' : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 + 1 := by exact_mod_cast hp
  have ha2 : (100 : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by gcongr
  have h₀ : ((a : ℝ) + 0.70) * 0.70 ≤ b := by
    have h : 0.705 * (a : ℝ) ≤ b := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    linarith
  have h₁ : (b : ℝ) ≤ ((a : ℝ) + 0.72) * 0.72 := by
    have h : (b : ℝ) ≤ 0.71 * (a : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    linarith
  let f := fun x : ℝ => ((a : ℝ) + x) * x
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨q, hq, h⟩ := intermediate_value_Icc
    (show (0.70 : ℝ) ≤ 0.72 by norm_num) hf.continuousOn
    (show (b : ℝ) ∈ Set.Icc (f 0.70) (f 0.72) from ⟨h₀, h₁⟩)
  exact ⟨q, hq.1, hq.2, h⟩

theorem exists_base (N : ℕ) : ∃ B : Base, N ≤ B.a := by
  obtain ⟨a, b, ha, hb, hp⟩ := pell_large (max N 100)
  obtain ⟨hN, ha'⟩ := max_le_iff.mp ha
  obtain ⟨q, h₁, h₂, hq⟩ := exists_q a b ha' hp
  exact ⟨⟨a, b, a + q, q, hp, ha', hb, h₁, h₂, rfl, hq⟩, hN⟩

namespace Base

variable (B : Base)

theorem q_pos : 0 < B.q := by linarith [B.hq₁]

theorem q_lt_one : B.q < 1 := by linarith [B.hq₂]

theorem alpha_ge : 100 ≤ B.α := by
  have h : (100 : ℝ) ≤ B.a := by exact_mod_cast B.ha
  linarith [B.hα, B.q_pos]

theorem alpha_gt_two : 2 < B.α := by linarith [B.alpha_ge]

theorem alpha_pos : 0 < B.α := by linarith [B.alpha_ge]

theorem alpha_quad : B.α ^ 2 = (B.a : ℝ) * B.α + B.b := by
  linear_combination B.α * B.hα + B.hmul

theorem neg_q_quad : (-B.q) ^ 2 = (B.a : ℝ) * -B.q + B.b := by
  linear_combination -B.q * B.hα + B.hmul

theorem coprime : B.a.Coprime B.b := by
  let g := B.a.gcd B.b
  have h₁ : g ∣ B.a ^ 2 := dvd_pow (Nat.gcd_dvd_left _ _) (by decide)
  have h₂ : g ∣ 2 * B.b ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right _ _) (by decide)) _
  rw [B.pell] at h₁
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₂).mp h₁)

open Polynomial

theorem integral : IsIntegral ℤ B.α := by
  refine ⟨X ^ 2 - (C (B.a : ℤ) * X + C (B.b : ℤ)), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [B.alpha_quad]

theorem other_root {z : ℂ} (hz : z ∈ (minpoly ℚ B.α).aroots ℂ)
    (hne : z ≠ (B.α : ℂ)) : z = -(B.q : ℂ) := by
  let p : ℚ[X] := X ^ 2 - (C (B.a : ℚ) * X + C (B.b : ℚ))
  have hp : aeval B.α p = 0 := by simp [p, B.alpha_quad]
  obtain ⟨w, hw⟩ := minpoly.dvd ℚ B.α hp
  have hz' : aeval z p = 0 := by
    rw [hw, map_mul, (mem_aroots'.mp hz).2, zero_mul]
  have hαc : (B.α : ℂ) = (B.a : ℂ) + B.q := by exact_mod_cast B.hα
  have hbc : (B.α : ℂ) * B.q = B.b := by exact_mod_cast B.hmul
  have hpz : (z - B.α) * (z + B.q) = 0 := by
    simp [p] at hz'
    linear_combination hz' - z * hαc - hbc
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hpz).resolve_left (sub_ne_zero.mpr hne))

theorem isPisot : IsPisot B.α := by
  refine ⟨by linarith [B.alpha_ge], B.integral, ?_⟩
  intro z hz hne
  rw [B.other_root hz hne, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos B.q_pos]
  exact B.q_lt_one

end Base

end P61
