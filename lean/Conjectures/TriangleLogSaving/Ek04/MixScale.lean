import Conjectures.TriangleLogSaving.Ek04.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A growing arithmetic progression of slopes and the two numerical budgets. -/

open Finset Filter

namespace EK04.Transfer

private lemma slope_set (Z : ℕ) (hZ : 16 ≤ Z) :
    ∃ S : Finset ℕ, (∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1) ∧
      Z ≤ 8*S.card ∧ S.card ≤ 2*Z := by
  let f := fun i : ℕ => 4*(Z/4+1+i)+1
  have hf : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    omega
  refine ⟨(range (Z/4-1)).image f, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hi
    dsimp only [f]
    omega
  · rw [card_image_of_injective _ hf, card_range]
    omega

private lemma power_gap {u A : ℝ} (hu : 1 ≤ u) (hA : A < u)
    {a b : ℕ} (h : a < b) : A*u^a < u^b := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  exact (mul_lt_mul_of_pos_right hA (pow_pos hu₀ a)).trans_le
    ((pow_succ' u a).ge.trans (pow_le_pow_right₀ hu h))

private lemma enough_slopes {u s : ℝ} {r a : ℕ} (ha : r*8 < a) (hu : 100000000 ≤ u) (hs : u^a ≤ 8*s) :
    3000000 < s * (1 / u^r)^8 := by
  have hu₀ : 0 < u := by linarith
  have h := power_gap (by linarith : 1 ≤ u) (by linarith : 24000000 < u)
    ha
  rw [div_pow, one_pow, ← pow_mul, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith only [h, hs]

private lemma exception_budget {u : ℝ} {r a b : ℕ} (ha : a*7 < b) (hb : r*4 ≤ b)
    (hu : 100000000 ≤ u) :
    35290 * (u^a)^7 * (1/u^b) ≤ 1 ∧ 1/u^b ≤ (1/u^r)^4 := by
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1 ≤ u := by linarith
  constructor
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul, ← pow_mul]
    exact (power_gap hu₁ (by linarith : 35290 < u) ha).le
  · rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hu₁ hb)

lemma bound_exception {s z η c h k : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 2*z) (hz : 1 ≤ z)
    (hc : 0 < c) (hη : 0 ≤ η) (hη' : η ≤ c^4) (ht : 35290*z^7*η ≤ 1)
    (hh : c ≤ h) (hk : c ≤ k) :
    10*(16*h^2*k^2 + η^2) + s*10*s^2*(20*z^2+1)^2*η^2 ≤ 256*h^2*k^2 := by
  have hz₀ := zero_lt_one.trans_le hz
  have h₁ : 20*z^2 + 1 ≤ 21*z^2 := by linarith only [one_le_pow₀ (n := 2) hz]
  have h₂ : s*10*s^2*(20*z^2+1)^2 ≤ 35280*z^7 := by
    calc
      _ ≤ (2*z)*10*(2*z)^2*(21*z^2)^2 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hs (by norm_num))
          (pow_le_pow_left₀ hs₀ hs 2) (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity) (by positivity)
      _ = _ := by ring
  have h₃ : 10 + s*10*s^2*(20*z^2+1)^2 ≤ 35290*z^7 := by
    linarith only [h₂, one_le_pow₀ (n := 7) hz]
  have h₄ : η ≤ h^2*k^2 := by
    refine hη'.trans ?_
    rw [show c^4=c^2*c^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ hc.le hh 2) (pow_le_pow_left₀ hc.le hk 2)
      (sq_nonneg _) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg η),
    mul_le_mul_of_nonneg_right ht hη, h₄, hη]

private theorem ample_general {r a b : ℕ} (ha : r*8 < a) (hab : a*7 < b) (hb : r*4 ≤ b) :
    ∀ᶠ U : ℕ in atTop,
    let Z := U^a
    let c := 1 / (U : ℝ)^r
    let η := 1 / (U : ℝ)^b
    1 ≤ Z ∧ 0 < c ∧ 0 ≤ η ∧ η ≤ c^4 ∧ 35290*(Z : ℝ)^7*η ≤ 1 ∧
      ∃ S : Finset ℕ, (∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1) ∧
        (S.card : ℝ) ≤ 2*(Z : ℝ) ∧ 3000000 < (S.card : ℝ)*c^8 := by
  filter_upwards [eventually_ge_atTop 100000000] with U hU
  have hu : (100000000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu₀ : 0 < U := by omega
  have hZ : 16 ≤ U^a := le_trans (by omega : 16 ≤ U) (Nat.le_self_pow (by omega) _)
  obtain ⟨S,hS,h₁,h₂⟩ := slope_set _ hZ
  have he := exception_budget hab hb hu
  refine ⟨le_trans (by decide) hZ, by positivity, by positivity, he.2, ?_,
    S, hS, by exact_mod_cast h₂, enough_slopes ha hu (by exact_mod_cast h₁)⟩
  rw [Nat.cast_pow]
  exact he.1

theorem ample : ∀ᶠ U : ℕ in atTop,
    let Z := U^800
    let c := 1 / (U : ℝ)^99
    let η := 1 / (U : ℝ)^10000
    1 ≤ Z ∧ 0 < c ∧ 0 ≤ η ∧ η ≤ c^4 ∧ 35290*(Z : ℝ)^7*η ≤ 1 ∧
      ∃ S : Finset ℕ, (∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1) ∧
        (S.card : ℝ) ≤ 2*(Z : ℝ) ∧ 3000000 < (S.card : ℝ)*c^8 :=
  ample_general (by decide) (by decide) (by decide)

end EK04.Transfer
