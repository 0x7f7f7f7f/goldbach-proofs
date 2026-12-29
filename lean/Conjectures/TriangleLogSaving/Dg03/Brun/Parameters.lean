import Conjectures.TriangleLogSaving.Dg03.Brun.Scale
import Conjectures.TriangleLogSaving.Fb09.MertensSharp

namespace Dg03.Brun
noncomputable section
open Finset

private def pool (a b : ℕ) : Finset ℕ := (Ioc (2^a) (2^b)).filter Nat.Prime

/-- Mertens on a dyadic interval, from Fb09.MertensSharp. -/
private lemma pool_vol :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      c₁ * ((a : ℝ) / b) ≤ vol (pool a b) ∧ vol (pool a b) ≤ c₂ * ((a : ℝ) / b) := by
  obtain ⟨c₁,h₁,c₂,h₂,h⟩ := Fb09.Sharp.prod_one_sub_inv_prime_bounds
  refine ⟨c₁,h₁,c₂,h₂,fun a b ha hab => ?_⟩
  have hA : 2 ≤ (2:ℕ)^a := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ha
  have hB := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hab
  have H := h ((2^a : ℕ):ℝ) ((2^b : ℕ):ℝ) (by exact_mod_cast hA) (by exact_mod_cast hB)
  rw [Nat.floor_natCast, Nat.floor_natCast, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, mul_div_mul_right _ _ (Real.log_pos (by norm_num)).ne'] at H
  exact H

private lemma weight_bounds {l r : ℕ} (hr : 16 ≤ r) (hab : r^10 ≤ l / r^10)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (hc₁ : c₁⁻¹ ≤ r) (hc₂ : c₂ ≤ r)
    (h : c₁ * (((r^10 : ℕ) : ℝ) / ((l / r^10 : ℕ):ℝ)) ≤ vol P ∧
       vol P ≤ c₂ * (((r^10 : ℕ) : ℝ) / ((l / r^10 : ℕ):ℝ))) :
    (l:ℝ) / (r:ℝ)^50 ≤ W P ∧ W P ≤ (l:ℝ) := by
  let b := l / r^10
  have hr₀ : 0 < r := by omega
  have hb : (0:ℝ) < b := by exact_mod_cast (lt_of_lt_of_le (by positivity) hab)
  have hvol := vol_pos hP
  have ha : (r:ℝ) ≤ ((r^10 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by decide) r
  have hba : (b:ℝ) ≤ l := by exact_mod_cast Nat.div_le_self l (r^10)
  have h₀ : 1 ≤ c₁ * ((r^10:ℕ) : ℝ) := by
    have hh := hc₁.trans ha
    rwa [← one_div, div_le_iff₀' h₁] at hh
  change c₁ * (((r^10:ℕ):ℝ) / b) ≤ vol P ∧ vol P ≤ c₂ * (((r^10:ℕ):ℝ) / b) at h
  rw [W, ← one_div]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hvol, one_mul]
    calc
      _ ≤ (l:ℝ) * ((r:ℝ) * (((r^10:ℕ):ℝ) / b)) :=
        mul_le_mul_of_nonneg_left
          (h.2.trans (mul_le_mul_of_nonneg_right hc₂ (by positivity))) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hb, ← mul_assoc]
        exact_mod_cast setup_lower hr hab
  · rw [div_le_iff₀' hvol]
    calc
      _ = (b:ℝ) / b := (div_self hb.ne').symm
      _ ≤ c₁ * (((r^10:ℕ):ℝ) / b) * (l:ℝ) := by
        rw [← mul_div_assoc, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (hba.trans (le_mul_of_one_le_left (by positivity) h₀)) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h.1 (by positivity)

lemma parameters :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Nonempty (Setup N) := by
  obtain ⟨c₁,h₁,c₂,_,h⟩ := pool_vol
  obtain ⟨N₀,hN₀⟩ := scales_eventually (max c₁⁻¹ c₂)
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨hr,hc,hl⟩ := hN₀ N hN
  obtain ⟨hab,hZ,hz,hsize⟩ := setup_size hr hl
  let a := R N ^ 10
  let b := L N / a
  have hr₀ : 1 ≤ R N := by omega
  have ha : 1 ≤ a := one_le_pow₀ hr₀
  have hP : ∀ p ∈ pool a b, Nat.Prime p ∧ 2^a ≤ p ∧ p ≤ 2^b := by
    intro p hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, (mem_Ioc.mp hi).1.le, (mem_Ioc.mp hi).2⟩
  have hW := weight_bounds hr hab (P := pool a b) (fun p hp => (hP p hp).1) h₁
    (max_le_iff.mp hc).1 (max_le_iff.mp hc).2 (h a b ha hab)
  have hn₀ : N ≠ 0 := by
    intro hn
    simp [hn,L,R] at hr
  have h₂ : 2^(L N) ≤ N := Nat.pow_log_le_self 2 hn₀
  have h₃ : L N ≤ 2^(R N + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L N)).le
  exact ⟨⟨pool a b, 2^a, 2^b, R N ^ 8, hr,
    (pow_le_pow_right₀ hr₀ (by decide : 5 ≤ 20)).trans hl, hP,
    one_le_pow₀ (by decide : 1 ≤ (2:ℕ)), hz.trans h₂, hW.1, hW.2, hZ, hsize.trans h₂,
    setup_save hr h₃⟩⟩

end
end Dg03.Brun
