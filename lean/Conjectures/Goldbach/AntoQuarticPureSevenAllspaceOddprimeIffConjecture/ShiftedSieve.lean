import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SharpSieve
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BlockCount

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-!
Uniform upper sieve for a ball in the power basis and a variable
rational conductor. No unit condition on the progression is needed.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Sieve
open Quartic7.Field Supply Semi Orders

theorem phi_inverse_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 0 < m → (m:ℝ)^4 / phiK (level m) ≤ A * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,h⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ)<0.01/4)
  refine ⟨A,hA,?_⟩
  intro m hm
  have hp (p) (hh : p ∈ primesAbove (level m)) := Covers.above_prime (scalar_pos hm) hh
  have hn (p) (hh : p ∈ primesAbove (level m)) : (p.absNorm:ℝ) ≤ (m:ℝ)^4 := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le (Covers.above_le (scalar_pos hm) hh)
    rw [modulus_absNorm (level m),idx_level] at hd
    exact_mod_cast Nat.le_of_dvd (by positivity : 0 < m^4) hd
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu := h ((m:ℝ)^4) (one_le_pow₀ hm') (primesAbove (level m)) hp hn
  rw [← rpow_natCast_mul (Nat.cast_nonneg m),
    show ((4:ℕ):ℝ)*(0.01/4) = 0.01 by norm_num] at hu
  have he : (phiK (level m):ℝ) / (m:ℝ)^4 = primeDensity (primesAbove (level m)) := by
    simpa only [idx_level,Nat.cast_pow,primeDensity] using Covers.phi_product (scalar_pos hm)
  rw [← inv_div,he,Desieve.density_inv_cost hp]
  refine le_trans ?_ hu
  exact prod_le_prod₀ (fun p h => add_nonneg zero_le_one (selCost_pos (hp p h)).le)
    (fun p h => add_le_add le_rfl (cost_le_twice (hp p h)))

private lemma coarse_arith {A C k m p y a l L : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hm : 0 < m) (hp : 0 < p) (hy : 0 < y) (ha : 0 ≤ a)
    (hφ : m^4 / p ≤ A * m^(0.01:ℝ)) (hl : L ≤ 4*l)
    (h : a*p*(0.999999*k*(0.01*l)) ≤ 1.000005 * ((2*C*y)^4)) :
    a*L ≤ (10000*A*C^4/k) * (y/m)^4 * m^(0.01:ℝ) := by
  have hx : a*L*p*k ≤ 10000*C^4*y^4 := by
    have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a*p*k)
    linarith only [h₁,h,show 0 ≤ C^4*y^4 by positivity]
  calc
    _ = a*L*p*k / (p*k) := by field_simp
    _ ≤ 10000*C^4*y^4 / (p*k) := div_le_div_of_nonneg_right hx (by positivity)
    _ = (10000*C^4/k) * (y/m)^4 * (m^4/p) := by field_simp
    _ ≤ (10000*C^4/k) * (y/m)^4 * (A * m^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = _ := by ring

theorem coarse_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
      ∀ H : ℝ, (T:ℝ)^(0.3:ℝ) ≤ H → H ≤ T → ∀ (c : Quad) (r : Edge.Grid m) (P : Finset Quad),
      (∀ x ∈ P, ‖x-c‖ ≤ H ∧ (nval x).Prime ∧ (T:ℝ)^(0.1:ℝ) < nval x ∧ Edge.reduce m x = r) →
      (P.card:ℝ) * log T ≤ C * (H/m)^4 * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,hφ⟩ := phi_inverse_bound
  have hk := dedekindZeta_residue_pos K
  obtain ⟨C,hC,hs⟩ := uniform_sieve (α:=0.01) (β:=0.02) (γ:=0.2) (d:=4) (μ:=0.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := zero_lt_one.trans_le hC
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    (hs (700*C) 1 (by positivity) zero_lt_one)
  have htend := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨10000*A*1^4/dedekindZeta_residue K,by positivity,?_⟩
  filter_upwards [htend.eventually (eventually_ge_atTop Y),eventually_ge_atTop 1] with T hT h₁
  intro m hm hm' H hH hH' c r P hP
  have ht₁ : 1 ≤ (T:ℝ) := by exact_mod_cast h₁
  have ht₀ := zero_lt_one.trans_le ht₁
  have hh₁ : 1 ≤ H := (one_le_rpow ht₁ (by norm_num : (0:ℝ) ≤ 0.3)).trans hH
  have hh := zero_lt_one.trans_le hh₁
  have hη : (idx (level m):ℝ) ≤ H^(0.2:ℝ) := by
    rw [idx_level,Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 4).trans
      (le_trans ?_ (Real.rpow_le_rpow (by positivity) hH (by norm_num)))
    rw [← rpow_mul ht₀.le,← rpow_mul_natCast ht₀.le]
    exact rpow_le_rpow_of_exponent_le ht₁ (by norm_num)
  have hl : log T ≤ 4 * log H := by
    have hj := log_le_log (by positivity) hH
    rw [log_rpow ht₀] at hj
    linarith [log_nonneg ht₁]
  obtain ⟨hR,hU⟩ := hY H (le_trans hT hH)
  obtain ⟨s,hmem,hu⟩ := uniform_block hC (one_le_rpow hh₁ (by norm_num)) hR c
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hv : 1 * H^(4:ℝ) ≤ (2*H)^4 := by
    rw [one_mul,rpow_ofNat]
    exact pow_le_pow_left₀ hh.le (by linarith) _
  have hw := hU (level m) (scalar_pos hm) hη s _ hv hu (Residue.equiv m r) P (by
    intro x hx
    obtain ⟨hx,hp,hn,hr⟩ := hP x hx
    refine ⟨(hmem x).mpr hx,?_,hp,lt_of_le_of_lt ?_ hn⟩
    · rw [← hr]
      exact (Residue.equiv_reduce m x).symm
    exact (rpow_le_rpow hh.le hH' (by norm_num : (0:ℝ) ≤ 0.02)).trans
      (rpow_le_rpow_of_exponent_le ht₁ (by norm_num)))
  exact coarse_arith zero_lt_one hk (by positivity) (by exact_mod_cast phi_pos (scalar_pos hm))
    hh (by positivity) (hφ m hm) hl (by simpa using hw)

end Quartic7.Sieve
end
end
