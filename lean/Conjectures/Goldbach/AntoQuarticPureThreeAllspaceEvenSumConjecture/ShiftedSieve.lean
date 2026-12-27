import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ShortSieve
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.UpperMoments

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ShiftedSieve, revision 2e79e8c715 (Apache-2.0).

section

/-!
Uniform upper sieve for a ball in the power basis and a variable
rational conductor. No unit condition on the progression is needed.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Sieve
open Quartic3.Field Supply Semi Orders LogGrid

theorem phi_inverse_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 0 < m → (m:ℝ)^4 / phiK (level m) ≤ A * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,h⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ)<0.01/4)
  refine ⟨A,hA,?_⟩
  intro m hm
  have hp (p) (hh : p ∈ primesAbove (level m)) := Covers.above_prime (scalar_pos hm) hh
  have hn (p) (hh : p ∈ primesAbove (level m)) : (p.absNorm:ℝ) ≤ (m:ℝ)^4 := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le (Covers.above_le (scalar_pos hm) hh)
    rw [show (modulus (level m)).absNorm = m^4 from idx_level m] at hd
    exact_mod_cast Nat.le_of_dvd (by positivity : 0 < m^4) hd
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu := h ((m:ℝ)^4) (one_le_pow₀ hm') (primesAbove (level m)) hp hn
  rw [← rpow_natCast_mul (Nat.cast_nonneg m),
    show ((4:ℕ):ℝ)*(0.01/4) = 0.01 by norm_num] at hu
  have he : (phiK (level m):ℝ) / (m:ℝ)^4 = primeDensity (primesAbove (level m)) := by
    have h := Covers.phi_product (scalar_pos hm)
    rw [idx_level,Nat.cast_pow] at h
    exact h
  rw [← inv_div,he,Desieve.density_inv_cost hp]
  refine le_trans ?_ hu
  exact prod_le_prod₀ (fun p h => add_nonneg zero_le_one (selCost_pos (hp p h)).le)
    (fun p h => add_le_add le_rfl (cost_le_twice (hp p h)))

private lemma coarse_arith {A C k m p y a l L : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hm : 0 < m) (hp : 0 < p) (hy : 0 < y) (ha : 0 ≤ a)
    (hφ : m^4 / p ≤ A * m^(0.01:ℝ)) (hl : L ≤ 4*l)
    (h : a*p*(0.999999*k*(0.01*l)) ≤ 1.000005 * ((2*C)^4*y^4)) :
    a*L ≤ (7000*A*C^4/k) * (y/m)^4 * m^(0.01:ℝ) := by
  have hx : a*L*p*k ≤ 7000*C^4*y^4 := by
    have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a*p*k)
    linarith only [h₁,h,show 0 ≤ C^4*y^4 by positivity]
  calc
    _ = a*L*p*k / (p*k) := by field_simp
    _ ≤ 7000*C^4*y^4 / (p*k) := div_le_div_of_nonneg_right hx (by positivity)
    _ = (7000*C^4/k) * (y/m)^4 * (m^4/p) := by field_simp
    _ ≤ (7000*C^4/k) * (y/m)^4 * (A * m^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = _ := by ring

theorem coarse_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
      ∀ H : ℝ, (T:ℝ)^(0.3:ℝ) ≤ H → H ≤ T → ∀ (c : Quad) (r : Edge.Grid m) (P : Finset Quad),
      (∀ x ∈ P, ‖x-c‖ ≤ H ∧ (nval x).Prime ∧ (T:ℝ)^(0.1:ℝ) < nval x ∧ Edge.reduce m x = r) →
      (P.card:ℝ) * log T ≤ C * (H/m)^4 * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,hφ⟩ := phi_inverse_bound
  obtain ⟨t,_,_,ht⟩ := exists_root
  let J := ‖(equiv ht).toContinuousLinearMap‖
  have hJ : 0 ≤ J := norm_nonneg _
  let C := J+10
  have hC : 0 < C := by dsimp [C]; positivity
  have hk := dedekindZeta_residue_pos K
  have hL : 0 < 2*C := by positivity
  have hs := short_window_sieve (α:=0.01) (β:=0.02) (γ:=0.2) (d:=4) (μ:=0.2)
    ht (borderCost_pos zero_lt_one (one_div_pos.mpr covol_pos) hL zero_lt_one)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hs
  have htend := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨7000*A*C^4/dedekindZeta_residue K,by positivity,?_⟩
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
  let u : Space := fun i => H⁻¹ * emb t c i - C
  have hidx : (idx (level m):ℝ) ≤ H^(0.2:ℝ) := by
    rw [idx_level,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hη 4).trans ?_
    rw [← rpow_mul_natCast hh.le]
    norm_num
  have hc₁ : 1 ≤ covol := by
    have h : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    unfold covol
    linarith
  have hc₂ : covol ≤ (2*C)^4 := by
    have h : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact le_trans (b:=(20:ℝ)^4) (by unfold covol; linarith)
      (pow_le_pow_left₀ (by norm_num) (by unfold C; linarith) _)
  have hv : 1 ≤ vol (rect u (2*C)) := by
    rw [vol,rect_volume u hL.le]
    exact (one_le_div covol_pos).mpr hc₂
  have hbound : vol (rect u (2*C)) ≤ (2*C)^4 := by
    rw [vol,rect_volume u hL.le]
    exact div_le_self (by positivity) hc₁
  have hv' : H^(4:ℝ) ≤ vol (rect u (2*C)) * H^4 := by
    rw [show H^(4:ℝ) = H^4 by norm_cast]
    exact le_mul_of_one_le_left (by positivity) hv
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hw := hY H (le_trans hT hH) (level m) (scalar_pos hm) hidx _ (rect_border u hL.le le_rfl)
    hv' (Residue.equiv m r) P (by
      intro x hx
      obtain ⟨hx,hp,hn,hr⟩ := hP x hx
      refine ⟨mem_rect.mpr ?_,?_,hp,lt_of_le_of_lt ?_ hn⟩
      · intro i
        have hb : ‖emb t (x-c)‖ < C*H := (emb_le_norm ht _).trans_lt
          ((mul_le_mul_of_nonneg_left hx hJ).trans_lt
            (mul_lt_mul_of_pos_right (by dsimp [C]; linarith) hh))
        rw [emb_sub] at hb
        have hq := (norm_le_pi_norm (emb t x - emb t c) i).trans_lt hb
        rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at hq
        simp only [Pi.smul_apply,smul_eq_mul,u]
        constructor <;> field_simp <;> linarith
      · rw [← hr,Residue.equiv_reduce]
      exact (rpow_le_rpow hh.le hH' (by norm_num : (0:ℝ) ≤ 0.02)).trans
        (rpow_le_rpow_of_exponent_le ht₁ (by norm_num)))
  exact coarse_arith hC hk (by positivity) (by exact_mod_cast phi_pos (scalar_pos hm)) hh
    (by positivity) (hφ m hm) hl (hw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbound (by positivity)) (by norm_num)))

end Quartic3.Sieve
end
end
