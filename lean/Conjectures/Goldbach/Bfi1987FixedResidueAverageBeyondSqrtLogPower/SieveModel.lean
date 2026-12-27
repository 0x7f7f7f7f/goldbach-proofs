import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorClass
-- SPDX-License-Identifier: Apache-2.0

/- The truncated singular series in a divisor basis. The identity for
the aggregate of the coefficients on each set of multiples is exact. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset ArithmeticFunction
open scoped BigOperators Classical

def mob (n : ℕ) := (moebius n : ℂ)
def massQ (q : ℕ) := mob q / (q.totient:ℂ)
def sieveC (D d : ℕ) := (d:ℂ) * ∑ k ∈ Icc 1 (D/d), mob k * massQ (d*k)
def model (D : ℕ) := divWeight (sieveC D)

lemma mob_le (n : ℕ) : ‖mob n‖ ≤ 1 := by
  rw [mob,Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n:=n))

lemma massQ_le {q : ℕ} (hq : 0 < q) : ‖massQ q‖ ≤ 1 := by
  have h : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [massQ,norm_div,Complex.norm_natCast,div_le_one (by positivity)]
  exact (mob_le _).trans h

lemma mob_cancel (w : ℕ) :
    conv (fun _ => 1) mob w = if w = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R:=ℂ)) w
  rw [coe_mul_zeta_apply] at h
  rw [conv]
  simp only [one_mul]
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun _ d => mob d)]
  simpa only [mob,intCoe_apply,ArithmeticFunction.one_apply] using h

lemma multiple_sum {d L H : ℕ} (hd : 0 < d) (hl : 0 < L) (F : ℕ → ℂ) :
    (∑ n ∈ Icc L H with d ∣ n, F n) =
      ∑ k ∈ Icc (lower L d) (H/d), F (d*k) := by
  symm
  refine sum_nbij' (d*·) (·/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hh := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ((mem_row hd hl).mp (mem_Ico.mpr ⟨hh.1,Nat.lt_succ_of_le hh.2⟩)),
      dvd_mul_right ..⟩
  · intro n hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    have hh := mem_Icc.mp hm
    have hc := mem_Ico.mp ((mem_row (b:=n/d) hd hl (U:=H)).mpr (by rw [Nat.mul_div_cancel' hv]; exact hh))
    exact mem_Icc.mpr ⟨hc.1,Nat.le_of_lt_succ hc.2⟩
  · intro k _
    exact Nat.mul_div_cancel_left _ hd
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2

lemma sieveC_zero {D d : ℕ} (hd : D < d) : sieveC D d = 0 := by
  simp [sieveC,Nat.div_eq_of_lt hd]

lemma sieveC_period {D q : ℕ} (hq : 0 < q) (hD : q ≤ D) :
    (∑ d ∈ Icc 1 D with q ∣ d, sieveC D d / (d:ℂ)) = massQ q := by
  rw [multiple_sum hq one_pos,show lower 1 q = 1 by simp [lower]]
  have he : (∑ n ∈ Icc 1 (D/q), conv (fun _ => 1) mob n * massQ (q*n)) = massQ q := by
    have h1 : 1 ≤ D/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa)
    simp [mob_cancel,ite_mul,h1]
  rw [section_rows (g:=fun n => massQ (q*n)) (by norm_num)] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i hi => ?_
  have hi0 := (mem_Icc.mp hi).1
  have hn : ((q*i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hq hi0).ne'
  rw [sieveC,mul_div_cancel_left₀ _ hn,one_mul,Nat.div_div_eq_div_mul,
    show lower 1 i = 1 by simp [lower]]
  simp only [mul_assoc]

lemma harmonic_short {D m : ℕ} (hD : 0 < D) (hm : m ≤ D) :
    (∑ k ∈ Icc 1 m, (k:ℝ)⁻¹) ≤ 1 + Real.log D := by
  have h := harmonic_le_one_add_log D
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hm)
    (fun _ _ _ => by positivity)) h

lemma sieveC_bound {D : ℕ} {W : ℝ} (hD : 0 < D) (hW : 0 ≤ W)
    (hr : ∀ d : ℕ, 0 < d → d ≤ D → (d:ℝ) ≤ d.totient * W)
    (d : ℕ) : ‖sieveC D d‖ ≤ W * (1 + Real.log D) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)
  by_cases hd : d = 0
  · rw [hd,sieveC,Nat.cast_zero,zero_mul,norm_zero]; positivity
  have h0 := Nat.pos_of_ne_zero hd
  rw [sieveC,mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_short hD (Nat.div_le_self D d)) hW)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have hdk := Nat.mul_pos h0 hk
  have hdt : 0 < (d*k).totient := Nat.totient_pos.mpr hdk
  have hle := hr (d*k) hdk (by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le h0).mp hk')
  rw [norm_mul,Complex.norm_natCast,norm_mul,massQ,norm_div,Complex.norm_natCast]
  calc
    _ ≤ (d:ℝ) * (1 * (1 / (d*k).totient)) := by
      gcongr <;> exact mob_le _
    _ ≤ _ := by
      rw [one_mul,← mul_div_assoc,mul_one,← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      simpa only [Nat.cast_mul,mul_comm W] using hle

lemma model_bound {D U : ℕ} {W : ℝ} (hD : 0 < D) (hW : 0 ≤ W)
    (hr : ∀ d : ℕ, 0 < d → d ≤ D → (d:ℝ) ≤ d.totient * W)
    (hc : ∀ n ≤ U, (n.divisors.card:ℝ) ≤ W)
    {n : ℕ} (hn : n ≤ U) : ‖model D n‖ ≤ W * (W * (1 + Real.log D)) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=n.divisors) (fun d _ => sieveC_bound hD hW hr d)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc n hn) (by positivity)

end Conjectures.Goldbach.Maynard11over21.Single
