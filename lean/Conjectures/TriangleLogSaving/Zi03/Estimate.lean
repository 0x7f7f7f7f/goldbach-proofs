import Mathlib

open Finset

namespace AntiThree

theorem estimate {ι : Type} (P : Finset ι) (g : ι → ℝ)
    (N L a c t : ℝ) (hn : 0 < N) (hl : 0 < L) (ha : 0 < a) (hc : 0 < c)
    (hP : 12 ≤ P.card) (hP' : a * N ≤ (P.card:ℝ) * L)
    (h0 : ∀ i, 0 ≤ g i)
    (h : ∀ i ∈ P, (1+c*t^2/N) * (g i)^6 ≤ 1) :
    ∏ i ∈ P, g i ≤ 1 / (1+(t / (Real.sqrt (12/(a*c)) * Real.sqrt L))^2) := by
  let q := P.card / 6
  have hq : (P.card:ℝ) ≤ 12*(q:ℝ) := by
    exact_mod_cast (show P.card ≤ 12*q by unfold q; omega)
  have hnq : q * 6 ≤ P.card := by unfold q; omega
  have hq' : a * N ≤ 12*(q:ℝ)*L := hP'.trans (mul_le_mul_of_nonneg_right hq hl.le)
  let w := c*t^2/N
  let z := t / (Real.sqrt (12/(a*c)) * Real.sqrt L)
  have hw : 0 ≤ w := by unfold w; positivity
  have h1 : z^2 ≤ q*w := by
    unfold z w
    rw [div_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt hl.le]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg t)]
  have hb : 1 + z^2 ≤ (1+w)^q :=
    (add_le_add_right h1 1).trans (one_add_mul_le_pow (by linarith : -2 ≤ w) q)
  have hprod : (1+w)^P.card * (∏ i ∈ P, g i)^6 ≤ 1 := by
    calc
      _ = ∏ i ∈ P, (1+w)*(g i)^6 := by rw [Finset.prod_mul_distrib, prod_const, prod_pow]
      _ ≤ ∏ _i ∈ P, (1 : ℝ) := Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (by positivity) (pow_nonneg (h0 _) _)) h
      _ = 1 := by simp
  have hsmall : (1+z^2)^6 ≤ (1+w)^P.card := calc
    _ ≤ ((1+w)^q)^6 := pow_le_pow_left₀ (by positivity) hb _
    _ = (1+w)^(q*6) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hnq
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  apply le_of_pow_le_pow_left₀ (by norm_num : (6:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_pow, one_pow]
  exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans hprod

end AntiThree
