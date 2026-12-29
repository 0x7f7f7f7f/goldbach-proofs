import Conjectures.TriangleLogSaving.Hd04.DCBad

open Finset

namespace HD04.DC

private theorem same_card {Y d : ℕ} {D : Finset ℕ}
    (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d) (hD : Thin Y d D) (X : ℕ) :
    ((same X D).card:ℝ) ≤ (X:ℝ)^2 * ((Y:ℝ)^52)⁻¹ := by
  calc
    _ ≤ ∑ t ∈ D, (X:ℝ)^2*((Y:ℝ)^52)⁻¹*(t:ℝ)⁻¹ := by
      unfold same
      refine card_cover fun t ht => ?_
      rw [card_product,Nat.cast_mul]
      have hpr := (hD.shape t ht).2.2
      have h1 := multiples_card X hpr.pos
      have h2 : (t:ℝ)⁻¹ ≤ ((Y:ℝ)^52)⁻¹ := by
        rw [← one_div, ← one_div ((Y:ℝ)^52)]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hD.large hy hd t ht).le)
      calc
        _ ≤ (X:ℝ)*(t:ℝ)⁻¹*((X:ℝ)*(t:ℝ)⁻¹) :=
          mul_le_mul h1 h1 (by positivity) (by positivity)
        _ ≤ (X:ℝ)*((Y:ℝ)^52)⁻¹*((X:ℝ)*(t:ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        _ = _ := by ring
    _ = (X:ℝ)^2 * ((Y:ℝ)^52)⁻¹ * mass D := by rw [mass,mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hD.upper

private theorem high_card {H : ℕ} {D : Finset ℕ}
    (hH : 1 ≤ H) (hD : ∀ t ∈ D, t.Prime) (X : ℕ) :
    ((high X H D).card:ℝ) ≤ ((X:ℝ)*mass D)^2 * (H:ℝ)⁻¹ := by
  calc
    _ ≤ ∑ i ∈ Ico H X, ((X:ℝ)*mass D)^2 * (((i+1:ℕ):ℝ)⁻¹)^2 := by
      unfold high
      refine card_cover fun i _ => ?_
      rw [card_product,Nat.cast_mul,← sq, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (cluster_card X hD (Nat.succ_pos i)) 2
    _ = ((X:ℝ)*mass D)^2 * ∑ i ∈ Ico H X, (((i+1:ℕ):ℝ)⁻¹)^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_tail hH X) (sq_nonneg _)

private theorem forbidden_card {D : Finset ℕ} (hD : ∀ t ∈ D, t.Prime) (X R : ℕ) :
    ((forbidden X R D).card:ℝ) ≤ 2*((X:ℝ)*mass D)^2 * mass (band_primes R) := by
  unfold forbidden
  rw [show mass (band_primes R) = ∑ p ∈ band_primes R, (p:ℝ)⁻¹ from rfl,mul_sum]
  refine card_cover fun p hp => ?_
  have hpr := (mem_filter.mp hp).2
  have hm := mass_nn D
  have hp1 := cluster_card X hD hpr.pos
  have hp2 : ((cluster X D 1).card:ℝ) ≤ (X:ℝ)*mass D := by
    simpa using cluster_card X hD (show 0 < 1 by decide)
  refine (card_union_bound _ _).trans ?_
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  exact (add_le_add
    (mul_le_mul hp1 hp2 (by positivity) (by positivity))
    (mul_le_mul hp2 hp1 (by positivity) (by positivity))).trans_eq (by ring)

theorem bad_card {Y d H : ℕ} {D : Finset ℕ} (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d)
    (hD : Thin Y d D) (hH : 1 ≤ H) (X R : ℕ) :
    ((bad X H R D).card:ℝ) ≤ (X:ℝ)^2 * ((Y:ℝ)^52)⁻¹ +
      ((X:ℝ)*mass D)^2 * (H:ℝ)⁻¹ + 2*((X:ℝ)*mass D)^2 * mass (band_primes R) := by
  have hp : ∀ t ∈ D, t.Prime := fun t ht => (hD.shape t ht).2.2
  exact (card_union_bound _ _).trans (add_le_add
    ((card_union_bound _ _).trans (add_le_add (same_card hy hd hD X) (high_card hH hp X)))
    (forbidden_card hp X R))

end HD04.DC
