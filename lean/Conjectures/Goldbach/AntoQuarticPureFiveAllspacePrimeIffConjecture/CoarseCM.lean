import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ShapeSieve
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.PrimeReplacement
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from ShiftedSieve in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Supply Semi Orders LogGrid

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
  have he : (phiK (level m):ℝ) / (m:ℝ)^4 = primeDensity (primesAbove (level m)) := by simpa only [primeDensity,idx_level,Nat.cast_pow] using Covers.phi_product (scalar_pos hm)
  rw [← inv_div,he,Desieve.density_inv_cost hp]
  refine le_trans ?_ hu
  exact prod_le_prod₀ (fun p h => add_nonneg zero_le_one (selCost_pos (hp p h)).le)
    (fun p h => add_le_add le_rfl (cost_le_twice (hp p h)))

private lemma coarse_arith {A k m p y a l L : ℝ} (hk : 0 < k)
    (hm : 0 < m) (hp : 0 < p) (hy : 0 < y) (ha : 0 ≤ a)
    (hφ : m^4 / p ≤ A * m^(0.01:ℝ)) (hl : L ≤ 4*l)
    (h : a*p*(0.999999*k*(0.01*l)) ≤ 1.000005 * (4^4*y^4)) :
    a*L ≤ (2000000*A/k) * (y/m)^4 * m^(0.01:ℝ) := by
  have hx : a*L*p*k ≤ 2000000*y^4 := by
    have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a*p*k)
    linarith only [h₁,h,show 0 ≤ y^4 by positivity]
  calc
    _ = a*L*p*k / (p*k) := by field_simp
    _ ≤ 2000000*y^4 / (p*k) := div_le_div_of_nonneg_right hx (by positivity)
    _ = (2000000/k) * (y/m)^4 * (m^4/p) := by field_simp
    _ ≤ (2000000/k) * (y/m)^4 * (A * m^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = _ := by ring

theorem coarse_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
      ∀ H : ℝ, (T:ℝ)^(0.3:ℝ) ≤ H → H ≤ T → ∀ (c : Quad) (r : Edge.Grid m) (P : Finset Quad),
      (∀ x ∈ P, ‖x-c‖ ≤ H ∧ (nval x).Prime ∧ (T:ℝ)^(0.1:ℝ) < nval x ∧ Edge.reduce m x = r) →
      (P.card:ℝ) * log T ≤ C * (H/m)^4 * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,hφ⟩ := phi_inverse_bound
  let t := Semi.rt
  have ht : t^4 = 5 := Semi.rt_spec.quart
  have hk := dedekindZeta_residue_pos K
  have hs := shape_sieve (L:=2) (J:=800000) (b:=1) (d:=1)
    (α:=0.01) (β:=0.02) (γ:=0.2) (μ:=0.2)
    ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hs
  have htend := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2000000*A/dedekindZeta_residue K,by positivity,?_⟩
  filter_upwards [htend.eventually (eventually_ge_atTop Y),eventually_ge_atTop 1] with T hT h₁
  intro m hm hm' H hH hH' c r P hP
  have ht₁ : 1 ≤ (T:ℝ) := by exact_mod_cast h₁
  have ht₀ := zero_lt_one.trans_le ht₁
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hη : (m:ℝ) ≤ H^(0.05:ℝ) := by
    refine hm'.trans (le_trans ?_ (Real.rpow_le_rpow (by positivity) hH (by norm_num)))
    rw [← rpow_mul ht₀.le]
    exact rpow_le_rpow_of_exponent_le ht₁ (by norm_num)
  have hl : log T ≤ 4 * log H := by
    have hj := log_le_log (by positivity) hH
    rw [log_rpow ht₀] at hj
    linarith [log_nonneg ht₁]
  let a : Space := fun i => (H⁻¹ • emb t c) i - 2
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have H1 : 1 ≤ H := (one_le_rpow ht₁ (by norm_num : (0:ℝ) ≤ 0.3)).trans hH
  have hu : H^(-0.00001:ℝ) ≤ 4 :=
    (rpow_le_one_of_one_le_of_nonpos H1 (by norm_num)).trans (by norm_num)
  have hη' : (idx (level m):ℝ) ≤ H^(0.2:ℝ) := by
    rw [idx_level,Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hη 4).trans_eq ?_
    rw [← rpow_mul_natCast hh.le]
    norm_num
  have hw := hY H (le_trans hT hH) (level m) (scalar_pos hm) hη' 4 _ hu (box_shape a)
    (Residue.equiv m r) P (by
      intro x hx
      obtain ⟨hx,hp,hn,hr⟩ := hP x hx
      refine ⟨block_iff.mpr ?_,?_,hp,lt_of_le_of_lt ?_ hn⟩
      · intro i
        have hq : ‖H⁻¹ • emb t x - H⁻¹ • emb t c‖ ≤ 1 := by
          rw [← smul_sub,← emb_sub,norm_smul_of_nonneg (inv_nonneg.mpr hh.le),
            emb,norm_coeff,inv_mul_le_iff₀ hh,mul_one]
          exact hx
        have hi := (norm_le_pi_norm _ i).trans hq
        rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
        dsimp only [a]
        constructor <;> linarith only [hi.1,hi.2]
      · rw [← hr]
        exact (Residue.equiv_reduce m x).symm
      exact (rpow_le_rpow hh.le hH' (by norm_num : (0:ℝ) ≤ 0.02)).trans
        (rpow_le_rpow_of_exponent_le ht₁ (by norm_num)))
  rw [block_measure a (by norm_num)] at hw
  exact coarse_arith hk (by positivity) (by exact_mod_cast phi_pos (scalar_pos hm)) hh (by positivity)
    (hφ m hm) hl hw

end Quartic5.Sieve

end
end
