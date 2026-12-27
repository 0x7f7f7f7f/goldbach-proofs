import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.DensityMu
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Basic

open Finset
noncomputable section
namespace FWL

def densityWide (n : ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ Ioc (U n) (B n), (wt n a : ℂ) * E ((a : ℝ) * α) / a

/-- Group by the cofactor of each large divisor. -/
private theorem density_expand (n : ℕ) (α : ℝ) :
    densityWide n α = ∑ k ∈ Icc 1 (B n),
      (∑ d ∈ Ioc (U n) (B n / k), densityMu ((k : ℝ) * α) d / d) / k := by
  simp only [densityWide, wt, Complex.ofReal_sum, sum_mul, sum_div]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij'
    (fun v : Sigma (fun _ : ℕ => ℕ) => (⟨v.1 / v.2, v.2⟩ : Sigma (fun _ : ℕ => ℕ)))
    (fun v : Sigma (fun _ : ℕ => ℕ) => (⟨v.2 * v.1, v.2⟩ : Sigma (fun _ : ℕ => ℕ)))
  · rintro ⟨a,d⟩ ha
    obtain ⟨ha, hd⟩ := mem_sigma.mp ha
    obtain ⟨hd, hu⟩ := mem_filter.mp hd
    have hk := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    have ha' := (mem_Ioc.mp ha).2
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk,(Nat.div_le_self _ _).trans ha'⟩,
      mem_Ioc.mpr ⟨hu,(Nat.le_div_iff_mul_le hk).mpr ?_⟩⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    exact ha'
  · rintro ⟨k,d⟩ hk
    obtain ⟨hk, hd⟩ := mem_sigma.mp hk
    have hk' : 0 < k := (mem_Icc.mp hk).1
    obtain ⟨hu,hd'⟩ := mem_Ioc.mp hd
    have hp := Nat.mul_pos (Nat.zero_lt_of_lt hu) hk'
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hu.trans_le (Nat.le_mul_of_pos_right _ hk'),
      (Nat.le_div_iff_mul_le hk').mp hd'⟩, mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hp.ne'⟩, hu⟩⟩
  · rintro ⟨a,d⟩ ha
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp ha).2).1
    change (⟨d * (a / d),d⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨a,d⟩
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨k,d⟩ hk
    have hd : 0 < d := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_sigma.mp hk).2).1
    change (⟨d * k / d,d⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨k,d⟩
    rw [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨a,d⟩ ha
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp ha).2).1
    dsimp [densityMu]
    rw [← mul_assoc (d : ℝ), ← Nat.cast_mul, Nat.mul_div_cancel' hd,
      div_div, ← Nat.cast_mul, Nat.mul_div_cancel' hd]

private theorem density_mean (n q : ℕ) :
    D n (U n) (B n) q =
      (∑ r ∈ units q, densityWide n ((r : ℝ) / q)) / q.totient := by
  simp only [D, ram, Z, densityWide, sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  ring

private theorem density_absorb {n : ℕ} (h : Good n) :
    densityCost n * (2 + L n) * L n ≤ (M n)⁻¹ := by
  have hL := h.nonneg
  have hM := h.m_pos
  have h2 : 2 + L n ≤ 3 * L n := by linarith only [h.one]
  have hb : 6 * L n ^ 4 ≤ M n := by
    calc
      _ ≤ L n * L n ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith only [h.big]) (by positivity)
      _ = L n ^ 5 := by ring
      _ ≤ L n ^ 100 := pow_le_pow_right₀ h.one (by norm_num)
      _ ≤ M n := h.l_m
  calc
    _ ≤ densityCost n * (3 * L n) * L n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (densityCost_nonneg n)) hL
    _ = 6 * L n ^ 4 / M n ^ 2 := by unfold densityCost; ring
    _ ≤ M n / M n ^ 2 := div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem density_cancel {n q : ℕ} (h : Good n) (hq : 0 < q)
    (hmu : ∀ t : ℕ, t ≤ n → ∀ α : ℝ,
      ‖∑ d ∈ Ioc (U n) t, densityMu α d / d‖ ≤ densityCost n * (2 + L n)) :
    ‖D n (U n) (B n) q‖ ≤ (M n)⁻¹ := by
  have hL := h.nonneg
  have hC := densityCost_nonneg n
  have hb := h.b_q.trans h.q_n
  have hw (α : ℝ) : ‖densityWide n α‖ ≤ (M n)⁻¹ := by
    rw [density_expand]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Icc 1 (B n), densityCost n * (2 + L n) * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_div, Complex.norm_natCast, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (hmu _ ((Nat.div_le_self _ _).trans hb) _) (by positivity)
      _ ≤ densityCost n * (2 + L n) * L n := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h.harmonic h.bpos hb) (by positivity)
      _ ≤ _ := density_absorb h
  rw [density_mean, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq : 0 < (q.totient : ℝ))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ units q, (M n)⁻¹ := sum_le_sum fun r _ => hw _
    _ = _ := by rw [sum_const, units_card, nsmul_eq_mul, mul_comm]

end FWL
