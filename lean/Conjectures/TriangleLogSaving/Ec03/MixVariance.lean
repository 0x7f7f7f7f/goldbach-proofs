import Conjectures.TriangleLogSaving.Ec03.FreqCollect
import Conjectures.TriangleLogSaving.Ec03.TransferSelect

/-!
The averaged derivative energies retain both factors of each positive mean.
The centered correlations have mean zero and tiny second moment, so the
two derivative energies may be multiplied even for the same increment.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EC03.Freq

open Transfer

variable {P : ℕ} [Fact P.Prime]

def corr (H : ZMod P → ℝ) (a d : ZMod P) : ℝ :=
  𝔼 x, delta (centered H) (a*d) x

lemma corr_zero (H : ZMod P → ℝ) (a : ZMod P) (ha : a ≠ 0) :
    (𝔼 d, corr H a d) = 0 := by
  have hz : (𝔼 y, centered H y) = 0 := by
    unfold centered
    rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hs (x : ZMod P) : (𝔼 d, centered H (x+a*d)) = 0 := by
    rw [← hz]
    exact Fintype.expect_equiv ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft x)) _ _ (fun _ => rfl)
  unfold corr delta
  rw [expect_comm]
  simp only [← mul_expect, hs, mul_zero, Fintype.expect_const]

lemma corr_small (H : ZMod P → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1)
    (η : ℝ) (he : ∀ i, ‖coeff (centered H) i‖ ≤ η) (a : ZMod P) (ha : a ≠ 0) :
    (𝔼 d, (corr H a d)^2) ≤ η^2 := by
  have h := coeff_delta_small (centered H) (center_unit hH) η he a 0 ha
  have h₀ (f : ZMod P → ℝ) : coeff f 0 = ((𝔼 x, f x : ℝ) : ℂ) := by
    rw [ofReal_avg]
    simp [coeff]
  simpa only [h₀, Complex.norm_real, Real.norm_eq_abs, sq_abs, corr] using h

lemma corr_identity (H : ZMod P → ℝ) (a d : ZMod P) :
    (𝔼 x, (H x + (𝔼 t, H t)^2) * (H (x+a*d) + (𝔼 t, H t)^2)) =
      ((𝔼 t, H t) + (𝔼 t, H t)^2)^2 + corr H a d := by
  have hs : (𝔼 x, H (x+a*d)) = 𝔼 x, H x :=
    Fintype.expect_equiv (Equiv.addRight (a*d)) _ _ (fun _ => rfl)
  simp only [corr, delta, centered, add_mul, mul_add, sub_mul, mul_sub,
    expect_add_distrib, expect_sub_distrib, ← mul_expect, ← expect_mul, hs, Fintype.expect_const]
  ring

lemma derivative_le (H A : ZMod P → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1)
    (hA : ∀ x, (A x)^2 ≤ H x + (𝔼 t, H t)^2) (a d : ZMod P) :
    (∑ i, amp A a d i) ≤ 4 * (𝔼 t, H t)^2 + corr H a d := by
  unfold amp
  rw [energy_coeff]
  calc
    _ ≤ 𝔼 x, (H x + (𝔼 t, H t)^2) * (H (x+a*d) + (𝔼 t, H t)^2) := by
      refine expect_le_expect fun x _ => ?_
      rw [delta, mul_pow]
      exact mul_le_mul (hA _) (hA _) (sq_nonneg _) (add_nonneg (hH _).1 (sq_nonneg _))
    _ ≤ _ := by
      rw [corr_identity]
      refine add_le_add ?_ le_rfl
      obtain ⟨h₀,h₁⟩ := mean_unit hH
      have ht : (𝔼 t, H t) + (𝔼 t, H t)^2 ≤ 2 * (𝔼 t, H t) := by nlinarith
      exact (pow_le_pow_left₀ (add_nonneg h₀ (sq_nonneg _)) ht 2).trans_eq (by ring)

lemma derivative_product (H K A B : ZMod P → ℝ)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hK : ∀ x, 0 ≤ K x ∧ K x ≤ 1)
    (hA : ∀ x, (A x)^2 ≤ H x + (𝔼 t, H t)^2)
    (hB : ∀ x, (B x)^2 ≤ K x + (𝔼 t, K t)^2)
    (η : ℝ) (hηH : ∀ i, ‖coeff (centered H) i‖ ≤ η)
    (hηK : ∀ i, ‖coeff (centered K) i‖ ≤ η)
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0) :
    (𝔼 d, (∑ i, amp A 3 d i) * ∑ i, amp B 2 d i) ≤
      16 * (𝔼 t, H t)^2 * (𝔼 t, K t)^2 + η^2 := by
  have hcross : (𝔼 d, corr H 3 d * corr K 2 d) ≤ η^2 := by
    have h : (𝔼 d, corr H 3 d * corr K 2 d) ≤
        𝔼 d, ((corr H 3 d)^2 + (corr K 2 d)^2) / 2 :=
      expect_le_expect fun d _ => by nlinarith [sq_nonneg (corr H 3 d - corr K 2 d)]
    rw [← expect_div, expect_add_distrib] at h
    linarith only [h, corr_small H hH η hηH 3 h3, corr_small K hK η hηK 2 h2]
  calc
    _ ≤ 𝔼 d, (4 * (𝔼 t, H t)^2 + corr H 3 d) * (4 * (𝔼 t, K t)^2 + corr K 2 d) := by
      refine expect_le_expect fun d _ => ?_
      have h₁ := derivative_le H A hH hA 3 d
      exact mul_le_mul h₁ (derivative_le K B hK hB 2 d) (sum_nonneg fun _ _ => amp_nonneg _ _ _ _)
        ((sum_nonneg fun _ _ => amp_nonneg _ _ _ _).trans h₁)
    _ ≤ _ := by
      simp only [add_mul, mul_add, expect_add_distrib, ← mul_expect, ← expect_mul,
        corr_zero H 3 h3, corr_zero K 2 h2, Fintype.expect_const, mul_zero, zero_mul,
        zero_add, add_zero]
      linarith only [hcross]

end EC03.Freq
