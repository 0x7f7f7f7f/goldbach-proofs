import Conjectures.TriangleLogSaving.Zi01.Base

noncomputable section
open scoped ComplexConjugate

namespace ZI

private theorem small_root (a b c u : ℂ) (hu : b*u^2+a*u+c = 0) (h : ‖u‖ ≤ 1) :
    ‖u‖ * ‖a‖ ≤ ‖b‖ + ‖c‖ := by
  have he : u*a = -(b*u^2+c) := by linear_combination hu
  calc
    _ = ‖b*u^2+c‖ := by rw [← norm_mul, he, norm_neg]
    _ ≤ ‖b*u^2‖ + ‖c‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_pow]
      exact add_le_add_left (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)) _

private theorem root_factor (a b c u : ℂ) (hu : b*u^2+a*u+c = 0) :
    ∃ (D : ℝ) (r : ℂ), 0 < D ∧ ‖r‖ ≤ 1 ∧ ‖r‖ * ‖a‖ ≤ ‖b‖ + ‖c‖ ∧
      ∀ t : ℝ, ‖e t-u‖ = D * ‖1-r*e t‖ := by
  rcases le_total ‖u‖ 1 with h | h
  · refine ⟨1, conj u, one_pos, by rwa [Complex.norm_conj], ?_, ?_⟩
    · rw [Complex.norm_conj]
      exact small_root a b c u hu h
    intro t
    have hz : e t * conj (e t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e_norm]
      simp
    have hz' : 1 - conj u * e t = e t * conj (e t - u) := by
      rw [map_sub, mul_sub, hz, mul_comm (e t)]
    rw [hz', norm_mul, e_norm, Complex.norm_conj, one_mul, one_mul]
  have hp : 0 < ‖u‖ := lt_of_lt_of_le one_pos h
  have hn : u ≠ 0 := norm_pos_iff.mp hp
  have hi : ‖u⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  refine ⟨‖u‖, u⁻¹, hp, hi, ?_, ?_⟩
  · rw [add_comm ‖b‖]
    apply small_root a c b u⁻¹ _ hi
    field_simp
    linear_combination hu
  intro t
  have he : e t - u = -(u * (1-u⁻¹*e t)) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, neg_sub]
  rw [he, norm_neg, norm_mul]

private theorem quad (a b c : ℂ) (hb : b ≠ 0) :
    ∃ u v : ℂ, ∀ z : ℂ, b*z^2+a*z+c = b*(z-u)*(z-v) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-4*b*c) (show 0 < 2 by decide)
  refine ⟨(-a+w)/(2*b), (-a-w)/(2*b), ?_⟩
  intro z
  field_simp
  linear_combination hw

theorem decompose (a b c : ℂ) (h : 0 < ‖a‖+‖b‖+‖c‖) :
    ∃ (d : ℝ) (r s : ℂ), 0 < d ∧ ‖r‖ ≤ 1 ∧ ‖s‖ ≤ 1 ∧
      (∀ t : ℝ, ‖a+b*e t+c*e (-t)‖ = d * ‖1-r*e t‖ * ‖1-s*e t‖) ∧
      (2*(‖b‖+‖c‖) ≤ ‖a‖ → ‖r‖ ≤ 2*(‖b‖+‖c‖)/‖a‖ ∧ ‖s‖ ≤ 2*(‖b‖+‖c‖)/‖a‖) := by
  have bound (r : ℂ) (hr : ‖r‖ * ‖a‖ ≤ ‖b‖ + ‖c‖) (ha : 2*(‖b‖+‖c‖) ≤ ‖a‖) :
      ‖r‖ ≤ 2*(‖b‖+‖c‖)/‖a‖ := by
    apply (le_div_iff₀ (by linarith : 0 < ‖a‖)).mpr
    linarith [norm_nonneg b, norm_nonneg c]
  have pol (t : ℝ) : ‖a+b*e t+c*e (-t)‖ = ‖b*(e t)^2+a*e t+c‖ := by
    have ht : e (-t) * e t = 1 := by rw [← e_add, neg_add_cancel, e_zero]
    have he : (a+b*e t+c*e (-t))*e t = b*(e t)^2+a*e t+c := by
      rw [add_mul, mul_assoc c, ht]
      ring
    rw [← he, norm_mul, e_norm, mul_one]
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · subst b
      subst a
      simp only [norm_zero, add_zero, zero_add] at h
      refine ⟨‖c‖, 0, 0, h, by simp, by simp, ?_, ?_⟩
      · intro t
        simp
      · intro _
        simp
    have hu : b*(-c/a)^2+a*(-c/a)+c = 0 := by
      rw [hb]
      field_simp
      ring
    obtain ⟨D,r,hD,hr,hr',er⟩ := root_factor a b c (-c/a) hu
    refine ⟨‖a‖ * D, r, 0, mul_pos (norm_pos_iff.mpr ha) hD, hr, by simp, ?_,
      fun H => ⟨bound r hr' H, by simp; positivity⟩⟩
    intro t
    have he : b*(e t)^2+a*e t+c = a*(e t-(-c/a)) := by
      rw [hb]
      field_simp
      ring
    rw [pol, he, norm_mul, er]
    simp [mul_assoc]
  obtain ⟨u,v,hq⟩ := quad a b c hb
  have hu : b*u^2+a*u+c = 0 := by simp [hq]
  have hv : b*v^2+a*v+c = 0 := by simp [hq]
  obtain ⟨D,r,hD,hr,hr',er⟩ := root_factor a b c u hu
  obtain ⟨E,s,hE,hs,hs',es⟩ := root_factor a b c v hv
  refine ⟨‖b‖*D*E, r, s, mul_pos (mul_pos (norm_pos_iff.mpr hb) hD) hE, hr, hs, ?_,
    fun H => ⟨bound r hr' H, bound s hs' H⟩⟩
  intro t
  rw [pol, hq, norm_mul, norm_mul, er, es]
  ring

end ZI
