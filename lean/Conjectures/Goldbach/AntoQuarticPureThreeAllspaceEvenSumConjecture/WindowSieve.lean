import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SieveWindow
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LocalWave

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ShiftedSieve, revision 2e79e8c715 (Apache-2.0).

section

/-! Selberg's square on a window with a uniform index-weighted discrepancy. -/
open Finset NumberField Real Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Sieve
open Quartic3.Field Supply Orders

variable {M : Level} {Z : ℕ} {s : Finset Quad} {V E : ℝ}

private lemma pack_total (A : Finset (Ideal O)) (Z : ℕ) :
    (∑ q ∈ selPack A Z, (6:ℝ)^q.card / period q) ≤ ∏ P ∈ A, (1 + 6/(P.absNorm:ℝ)) := by
  rw [prod_one_add]
  simp only [prod_div_distrib,prod_const,period,Nat.cast_prod]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private def weightCost (A : Finset (Ideal O)) : ℝ :=
  (∏ P ∈ A, (1 + 3/(P.absNorm:ℝ))) * ∏ P ∈ A, (1 + 6/(P.absNorm:ℝ))

private lemma coeff_total {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (hz : 1 ≤ Z) :
    (∑ q ∈ selPack A (Z*Z), |ramCoeff A Z Z q| * 2^q.card) ≤ weightCost A := by
  let B := ∏ P ∈ A, (1 + 3/(P.absNorm:ℝ))
  have hB : 0 ≤ B := prod_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pack_total A (Z*Z)) hB)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_right (ramCoeff_bound hp hz hz (pack_mem.mp hq).1)
    (by positivity : 0 ≤ (2:ℝ)^q.card)).trans_eq ?_
  rw [show (6:ℝ) = 3*2 by norm_num,mul_pow]
  ring

private lemma sum_weight {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (r : Residue.Ring M) (Z : ℕ) :
    (∑ x ∈ cellPoints s r, selWeight A Z (hitPrimes A (ofQuad x)) ^ 2) =
      ∑ q ∈ selPack A (Z*Z), ramCoeff A Z Z q * ∑ x ∈ cellPoints s r, ramValue q (ofQuad x) := by
  simp only [sq,selWeight_expansion hp]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => congrArg (_ * ·) (ram_hit (pack_mem.mp hq).1 _)

private lemma Window.weight_bound (hw : Window M Z s V E) (he : 0 ≤ E) (r : Residue.Ring M)
    (hz : 1 ≤ Z) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (ho : ∀ P ∈ A, ¬ P ∣ modulus M) :
    (idx M:ℝ) * (∑ x ∈ cellPoints s r, selWeight A Z (hitPrimes A (ofQuad x)) ^ 2) ≤
      V * selCov A Z Z + E * weightCost A := by
  have h₀ : ∅ ∈ selPack A (Z*Z) := pack_mem.mpr
    ⟨empty_subset _,by simpa [period] using Nat.mul_le_mul hz hz⟩
  have hmain : V * selCov A Z Z =
      ∑ q ∈ selPack A (Z*Z), ramCoeff A Z Z q * (V * if q = ∅ then 1 else 0) := by
    rw [sum_eq_single_of_mem ∅ h₀ (by intros; simp_all only [ite_false,mul_zero])]
    rw [ite_eq_left rfl,mul_one,ramCoeff_empty hp,mul_comm]
  rw [sum_weight hp,← sub_le_iff_le_add',hmain,mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_total hp hz) he)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hs,hz'⟩ := pack_mem.mp hq
  have hb := hw.ram_estimate he r q (fun p h => hp p (hs h)) (fun p h => ho p (hs h)) hz'
  rw [mul_left_comm,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_left_comm E]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private lemma Window.count_bound (hw : Window M Z s V E) (he : 0 ≤ E) (r : Residue.Ring M)
    (hz : 1 ≤ Z) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (ho : ∀ P ∈ A, ¬ P ∣ modulus M) (P : Finset Quad)
    (hP : ∀ x ∈ P, x ∈ s ∧ Residue.res M x = r ∧ good x ∧ Z < nval x) :
    (idx M:ℝ) * P.card ≤ V * selCov A Z Z + E * weightCost A := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw.weight_bound he r hz hp ho)
  have hs : P ⊆ cellPoints s r := fun x hx =>
    mem_filter.mpr ⟨(hP x hx).1,(hP x hx).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  rw [show (P.card:ℝ) = ∑ _ ∈ P, (1:ℝ) by simp]
  exact sum_le_sum fun x hx => by
    rw [selWeight_large hp hz (hP x hx).2.2.1 (hP x hx).2.2.2,one_pow]


private lemma prime_cost {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Z : ℕ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, P.absNorm ≤ Z) →
      weightCost A * (c * log Z) ≤ B * (Z:ℝ)^(0.000003:ℝ) := by
  have hδ : 0 < (0.000001:ℝ) := by norm_num
  obtain ⟨B,hB,h₁⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 3) hδ
  obtain ⟨D,hD,h₂⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 6) hδ
  refine ⟨B*D,by positivity,?_⟩
  have hlim : ∀ᶠ x : ℝ in atTop, c * log x ≤ x^(0.000001:ℝ) := by
    filter_upwards [((isLittleO_log_rpow_atTop hδ).const_mul_left c).bound zero_lt_one,
      eventually_gt_atTop (0:ℝ)] with x hx hx'
    change ‖c * log x‖ ≤ 1 * ‖x^(0.000001:ℝ)‖ at hx
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x^(0.000001:ℝ)),Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,eventually_ge_atTop 1] with Z hl hz
  intro A hp hA
  have hz' : 1 ≤ (Z:ℝ) := by exact_mod_cast hz
  have hZ := zero_lt_one.trans_le hz'
  have hA' (P) (hP : P ∈ A) : (P.absNorm:ℝ) ≤ Z := by exact_mod_cast hA P hP
  have hcost := mul_le_mul (h₁ Z hz' A hp hA') (h₂ Z hz' A hp hA')
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  refine (mul_le_mul hcost hl (mul_nonneg hc.le (log_nonneg hz')) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, mul_assoc (B*D),← rpow_add hZ,← rpow_add hZ]
  norm_num

private lemma main_error {m p a d c u v e g b : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hm : m * d = p) (hc : 0 ≤ c) (hv : 0 ≤ v) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hcov : d * c * u ≤ 1) (hcost : g * c ≤ b) (hbound : m * a ≤ v * u + e * g) :
    a * p * c ≤ v + e * b := by
  calc
    _ = m * a * (d*c) := by rw [← hm]; ring
    _ ≤ (v*u + e*g) * (d*c) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = v * (d*c*u) + e * (d*(g*c)) := by ring
    _ ≤ v + e * b := add_le_add (mul_le_of_le_one_right hv hcov)
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hd').trans hcost) he)

theorem window_sieve :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Z : ℕ in atTop, ∀ M : Level, 0 < M →
      ∀ (s : Finset Quad) (V E : ℝ), 0 ≤ V → 0 ≤ E → Window M Z s V E →
      ∀ (r : Residue.Ring M) (P : Finset Quad),
      (∀ x ∈ P, x ∈ s ∧ Residue.res M x = r ∧ good x ∧ Z < nval x) →
      (P.card:ℝ) * phiK M * (0.999999 * dedekindZeta_residue K * log Z) ≤
        V + E * (B * (Z:ℝ)^(0.000003:ℝ)) := by
  have hk := dedekindZeta_residue_pos K
  have hc : 0 < 0.999999 * dedekindZeta_residue K := by positivity
  obtain ⟨B,hB,hcost⟩ := prime_cost hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hcost,selCov_bound hc (by linarith),eventually_ge_atTop 1] with Z hb hcov hz
  intro M hm s V E hv he hw r P hP
  let A := (idealBall K Z).filter fun p => Prime p ∧ p ∉ primesAbove M
  have hp (p) (h : p ∈ A) : Prime p := (mem_filter.mp h).2.1
  have ho (p) (h : p ∈ A) : ¬ p ∣ modulus M := by
    intro hh
    apply (mem_filter.mp h).2.2
    exact (mem_idealPrimeFactors (modulus_ne hm)).mpr
      ⟨Ideal.isPrime_of_prime (hp _ h),Ideal.dvd_iff_le.mp hh⟩
  have hf (p) (h : p ∈ primesAbove M) : Prime p := Covers.above_prime hm h
  have hh := hcov A (primesAbove M) hp hf
    (disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2.2 ha)
    fun p hpn hn => or_iff_not_imp_left.mpr fun hn' =>
      mem_filter.mpr ⟨mem_idealBall.mpr ⟨hpn.ne_zero,hn⟩,hpn,hn'⟩
  have ht := hb A hp fun p h => (mem_idealBall.mp (mem_filter.mp h).1).2
  refine main_error (primeDensity_pos hf).le (primeDensity_le_one hf) ?_
    (mul_nonneg hc.le (log_nonneg (show 1 ≤ (Z:ℝ) by exact_mod_cast hz))) hv he
    (by
      unfold weightCost
      exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
        (prod_nonneg fun _ _ => by positivity))
    hh ht (hw.count_bound he r hz hp ho P hP)
  have hφ : (phiK M:ℝ) / (idx M:ℝ) = primeDensity (primesAbove M) := Covers.phi_product hm
  rw [← hφ,mul_div_cancel₀ _ (by exact_mod_cast (idx_pos hm).ne' : (idx M:ℝ) ≠ 0)]

end Quartic3.Sieve

end
end
