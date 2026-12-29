import Conjectures.TriangleLogSaving.Dg03.Brun.Collision

namespace Dg03.Brun
noncomputable section
open Finset

structure Setup (N : ℕ) where
  P : Finset ℕ
  Z : ℕ
  z : ℕ
  k : ℕ
  hR : 16 ≤ R N
  hL : R N ^ 5 ≤ L N
  hP : ∀ p ∈ P, p.Prime ∧ Z ≤ p ∧ p ≤ z
  hz : 1 ≤ z
  hrough : z^3 ≤ N
  hW₀ : (L N : ℝ) / (R N : ℝ)^50 ≤ W P
  hW₁ : W P ≤ (L N : ℝ)
  hZ : 2^(2*k+1) ≤ Z
  hsize : z^(2 * (2*k+1)) * 2^(2*k+1) ≤ N
  hsave : 4 * (L N^(R N^5))^4 ≤ 2^(2*k+1)

variable {N : ℕ}

lemma Setup.primes (s : Setup N) : ∀ p ∈ s.P, p.Prime :=
  fun p hp => (s.hP p hp).1

lemma Setup.small (s : Setup N) : 5 ≤ R N ^ 5 ∧ 5 ≤ L N := by
  have h : 5 ≤ R N ^ 5 :=
    (by decide : 5 ≤ (16:ℕ)^5).trans (Nat.pow_le_pow_left s.hR _)
  exact ⟨h, h.trans s.hL⟩

lemma Setup.weight_bound (s : Setup N) {m : ℕ} (hm : m ≤ R N ^ 5) :
    W s.P ^ m ≤ (L N : ℝ) ^ (R N ^ 5) ∧
    (m:ℝ)^2 * W s.P + (m:ℝ)^3 * (L N + 5) ≤ ((L N:ℝ) ^ (R N ^ 5))^2 := by
  have hL : (5:ℝ) ≤ L N := by exact_mod_cast s.small.2
  have hl : (1:ℝ) ≤ L N := by linarith only [hL]
  have hW₀ : 0 ≤ W s.P := zero_le_one.trans (one_le_W s.primes)
  have hW := s.hW₁
  have hml : (m:ℝ) ≤ L N := by exact_mod_cast hm.trans s.hL
  refine ⟨(pow_le_pow_left₀ hW₀ hW _).trans (pow_le_pow_right₀ hl hm), ?_⟩
  calc
    _ ≤ (L N:ℝ)^2 * L N + (L N:ℝ)^3 * ((L N:ℝ) + 5) := by gcongr
    _ = 6 * (L N:ℝ)^3 + (L N:ℝ)^4 := by ring
    _ ≤ 6 * (L N:ℝ)^4 + (L N:ℝ)^4 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hl (by decide : 3 ≤ 4)) (by norm_num)) _
    _ ≤ (L N:ℝ)^6 := by
      have h : (7:ℝ) ≤ (L N:ℝ)^2 := by nlinarith only [hL]
      linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L N:ℝ)^4)]
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hl (by have := s.small.1; omega)

private lemma absorb {N n U E Q Z H v w m : ℝ}
    (hn : 0 ≤ n) (hN : n ≤ N) (hU : 1 ≤ U)
    (hQ : 0 < Q) (hZ : Q ≤ Z)
    (he : E * Q ≤ N) (hs : 4 * U^4 ≤ Q)
    (hw : 0 ≤ w) (hw' : w ≤ U)
    (hm : |m - v| ≤ U^2 / Z) (hv : w * v = 1)
    (hH : |H - n*m| ≤ 2 * E + n * (w^2 / Q)) :
    |w * H - n| ≤ N / U := by
  have hN₀ := hn.trans hN
  have hU₀ := zero_lt_one.trans_le hU
  have he' := (le_div_iff₀ hQ).mpr he
  have hu : 1 ≤ U^2 := one_le_pow₀ hU
  have hu' : N / Q ≤ N * U^2 / Q :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hN₀ hu) hQ.le
  have hw₂ : w^2 ≤ U^2 := pow_le_pow_left₀ hw hw' _
  have h₁ : |H - n*m| ≤ 2 * (N * U^2 / Q) + N * (U^2 / Q) :=
    hH.trans (add_le_add (mul_le_mul_of_nonneg_left (he'.trans hu') zero_le_two)
      (mul_le_mul hN (div_le_div_of_nonneg_right hw₂ hQ.le) (by positivity) hN₀))
  have h₂ : |m - v| ≤ U^2 / Q :=
    hm.trans (div_le_div_of_nonneg_left (sq_nonneg U) hQ hZ)
  have h₃ : |H - n*v| ≤ 4 * N * U^2 / Q := by
    apply (abs_sub_le H (n*m) (n*v)).trans
    rw [← mul_sub, abs_mul, abs_of_nonneg hn]
    have h := mul_le_mul hN h₂ (abs_nonneg _) hN₀
    calc
      _ ≤ 2 * (N * U^2 / Q) + N * (U^2 / Q) + N * (U^2 / Q) := add_le_add h₁ h
      _ = _ := by ring
  rw [show w * H - n = w * (H - n*v) by rw [mul_sub, mul_left_comm w n, hv, mul_one]]
  rw [abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul hw' h₃ (abs_nonneg _) hU₀.le).trans ?_
  rw [le_div_iff₀ hU₀, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hQ]
  linarith only [mul_le_mul_of_nonneg_left hs hN₀]

lemma Setup.normalized (s : Setup N) (C : Finset ℤ) (hcard : C.card ≤ R N ^ 5)
    (hC : ∀ c ∈ C, |c| ≤ 5 * (N:ℤ)) (a : ℤ) (n : ℕ) (hn : n ≤ N) :
    |W s.P ^ C.card * (∑ x ∈ Ico a (a + n), sift s.P C x) - (n:ℝ)| ≤
      (N:ℝ) / (L N:ℝ)^(R N^5) := by
  let D := 2 * s.k + 1
  have hd : 0 < s.Z := lt_of_lt_of_le (by positivity) s.hZ
  have hw₀ := one_le_W s.primes
  obtain ⟨hw,hm⟩ := s.weight_bound hcard
  have hmodel := model_error C s.P hd hC (fun p hp => ⟨(s.hP p hp).1, (s.hP p hp).2.1⟩)
  have hsift := sieve_error C s.P a n s.hz (fun p hp => ⟨(s.hP p hp).1, (s.hP p hp).2.2⟩) s.k
  rw [mul_comm 2 C.card, pow_mul (W s.P)] at hsift
  refine absorb (E := (s.z:ℝ)^(2*D)) (Q := (2:ℝ)^D) (Z := (s.Z:ℝ))
    (v := vol s.P ^ C.card) (m := model s.P C)
    (Nat.cast_nonneg _) (by exact_mod_cast hn) (one_le_pow₀ ?_) (by positivity)
    (by exact_mod_cast s.hZ) (by exact_mod_cast s.hsize) (by exact_mod_cast s.hsave)
    (pow_nonneg (zero_le_one.trans hw₀) _) hw
    (hmodel.trans (div_le_div_of_nonneg_right hm (by positivity))) ?_ hsift
  · exact_mod_cast (by have := s.small.2; omega : 1 ≤ L N)
  · rw [← mul_pow, W, inv_mul_cancel₀ (vol_pos s.primes).ne', one_pow]

end
end Dg03.Brun
