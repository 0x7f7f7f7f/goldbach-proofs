import Conjectures.TriangleLogSaving.Dg03.Brun.Crt

namespace Dg03.Brun
noncomputable section
open Finset

private lemma prod_injective (S T : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (h : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S ⊆ T := by
  intro p hp
  by_contra hpt
  have hc : p.Coprime (∏ q ∈ T, q) :=
    Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hS p hp) (hT q hq)).mpr (fun e => hpt (e ▸ hq))
  rw [← h] at hc
  exact (hS p hp).coprime_iff_not_dvd.mp hc (Finset.dvd_prod_of_mem _ hp)

private lemma level_card {z D : ℕ} {A : Finset (Finset ℕ)}
    (hpr : ∀ S ∈ A, ∀ p ∈ S, Nat.Prime p)
    (hb : ∀ S ∈ A, (∏ p ∈ S, p) ≤ z^D) : A.card ≤ z^D := by
  have h : A.card ≤ (Icc 1 (z^D)).card := by
    apply card_le_card_of_injOn (fun S : Finset ℕ => ∏ p ∈ S, p)
    · intro S hS
      exact mem_Icc.mpr ⟨prod_pos fun p hp => (hpr S hS p hp).pos, hb S hS⟩
    · intro S hS T hT e
      exact Subset.antisymm (prod_injective S T (hpr S hS) (hpr T hT) e)
        (prod_injective T S (hpr T hT) (hpr S hS) e.symm)
  simpa using h

lemma level_error (C : Finset ℤ) (a : ℤ) (n : ℕ)
    {z D : ℕ} (hz : 1 ≤ z) (A : Finset (Finset ℕ))
    (hpr : ∀ S ∈ A, ∀ p ∈ S, Nat.Prime p ∧ p ≤ z)
    (hsize : ∀ S ∈ A, S.card ≤ D)
    (w : Finset ℕ → ℝ) (hw : ∀ S, |w S| ≤ 1) :
    |(∑ x ∈ Ico a (a + n), ∑ S ∈ A, w S * ∏ p ∈ S, hit C x p) -
      (n : ℝ) * ∑ S ∈ A, w S * ∏ p ∈ S, density C p| ≤ (z : ℝ)^(2 * D) := by
  have hb (S : Finset ℕ) (hS : S ∈ A) : (∏ p ∈ S, p) ≤ z^D :=
    (prod_le_pow_card S (fun i => i) z (fun i hi => (hpr S hS i hi).2)).trans
      (pow_le_pow_right₀ hz (hsize S hS))
  have hA : (A.card : ℝ) ≤ (z : ℝ)^D := by
    exact_mod_cast level_card (fun S hS p hp => (hpr S hS p hp).1) hb
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ A, |(∑ x ∈ Ico a (a + n), w S * ∏ p ∈ S, hit C x p) -
        (n : ℝ) * (w S * ∏ p ∈ S, density C p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ A, (z : ℝ)^D := by
      refine sum_le_sum fun S hS => ?_
      rw [← mul_sum, mul_left_comm (n : ℝ) (w S), ← mul_sub, abs_mul]
      have h := (crt_error C S (fun p hp => (hpr S hS p hp).1) a n).trans
        (by exact_mod_cast hb S hS : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (z : ℝ)^D)
      exact (mul_le_mul (hw S) h (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = (A.card : ℝ) * (z : ℝ)^D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hA (by positivity)

def vol (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
def W (P : Finset ℕ) : ℝ := (vol P)⁻¹

lemma factor_mem {p : ℕ} (hp : p.Prime) :
    0 < 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h), sub_le_self _ (by positivity)⟩

lemma vol_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < vol P :=
  prod_pos fun p hp => (factor_mem (hP p hp)).1

lemma one_le_W {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 1 ≤ W P := by
  have h : vol P ≤ 1 := prod_le_one₀ (fun p hp => (factor_mem (hP p hp)).1.le)
    (fun p hp => (factor_mem (hP p hp)).2)
  exact (one_le_inv₀ (vol_pos hP)).mpr h

lemma factor_upper {p : ℕ} (hp : p.Prime) : 1 + 1 / (p : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  rw [← one_div (1 - _), le_div_iff₀ (factor_mem hp).1]
  nlinarith only [sq_nonneg (1 / (p:ℝ))]

lemma density_upper (C : Finset ℤ) (p : ℕ) : density C p ≤ (C.card : ℝ) / p :=
  div_le_div_of_nonneg_right (by exact_mod_cast (card_image_le : (roots C p).card ≤ C.card))
    (by positivity)

lemma tail_bound (C : Finset ℤ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (D : ℕ) : (∑ S ∈ P.powersetCard D, ∏ p ∈ S, density C p) ≤
      W P ^ (2 * C.card) / 2^D := by
  rw [le_div_iff₀' (by positivity : (0:ℝ) < 2^D), mul_sum]
  calc
    _ = ∑ S ∈ P.powersetCard D, ∏ p ∈ S, 2 * density C p := by
      apply sum_congr rfl
      intro S hS
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, 2 * density C p := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun S hS => mem_powerset.mpr (mem_powersetCard.mp hS).1
      · intro S hS _
        exact prod_nonneg fun p hp => mul_nonneg zero_le_two
          (density_mem C (hP p (mem_powerset.mp hS hp))).1
    _ = ∏ p ∈ P, (1 + 2 * density C p) := (prod_one_add P).symm
    _ ≤ ∏ p ∈ P, ((1 - 1 / (p:ℝ))⁻¹) ^ (2 * C.card) := by
      refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one
        (mul_nonneg zero_le_two (density_mem C (hP p hp)).1)) fun p hp => ?_
      have hu := density_upper C p
      calc
        _ ≤ 1 + ((2 * C.card : ℕ) : ℝ) * (1 / (p:ℝ)) := by
          push_cast
          rw [div_eq_mul_inv] at hu
          rw [one_div]
          linarith only [hu]
        _ ≤ (1 + 1 / (p:ℝ)) ^ (2 * C.card) :=
          one_add_mul_le_pow ((by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (factor_upper (hP p hp)) _
    _ = _ := by rw [prod_pow, prod_inv_distrib]; rfl

end
end Dg03.Brun
