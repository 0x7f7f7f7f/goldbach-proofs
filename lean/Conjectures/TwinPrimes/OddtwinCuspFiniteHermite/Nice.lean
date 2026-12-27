import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Cloud

/- We use quietsmile's DSWBlock regularity and total mass on the plane,
with the congruence line for wuyichao71's CGU correspondence. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

private theorem spray_total {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
    (π : K[X] →+* R) {n : ℕ} (x : Site K) (hn : x.ht < n) :
    (∑ p ∈ cells K n, (siteWeight p : ℂ) * total (spray π x p)) = (copies R : ℂ) := by
  have one_spin (r : GroupAt x) :
      (∑ p ∈ cells K n, (siteWeight p : ℂ) * total (atom π (spin x r) p)) =
        (siteWeight x.key : ℂ) * (copies R : ℂ) := by
    have hm : (spin x r).key ∈ cells K n :=
      mem_product.mpr ⟨mem_range.mpr hn, mem_univ _⟩
    rw [sum_eq_single_of_mem _ hm]
    · rw [atom, ite_eq_left rfl, line_total π (spin x r).one]
      rfl
    · intro p _ hp
      rw [atom, ite_eq_right (Ne.symm hp), map_zero, mul_zero]
  simp only [spray, map_sum, mul_sum]
  rw [sum_comm]
  simp only [one_spin, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm _ (siteWeight x.key : ℂ), spin_card, one_mul]

theorem nice {K I R : Type} [Field K] [Fintype K] [Fintype I] [CommRing R] [Fintype R]
    (π : K[X] →+* R) {b : K[X]} {n : ℕ} (X : I → Site K) (z : I → ℂ)
    (hn : ∀ i, (X i).ht < n) (hb : ∀ i, FitsAt b (X i).key) (hz : ∑ i, z i = 0) :
    Nice b n (cloud π X z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold cloud
    refine Regular.sum fun i _ => Regular.smul ?_ _
    unfold spray
    refine Regular.sum fun r _ => ?_
    unfold atom
    split
    · exact line_regular π _
    · simpa using (line_regular π (X i).U).smul (0 : ℂ)
  · intro p hp
    have hne (i : I) (r : GroupAt (X i)) : (spin (X i) r).key ≠ p :=
      fun h => hp (h ▸ spin_fits (hb i) r)
    simp [cloud, spray, atom, hne]
  · simp only [cloud, map_sum, map_smul, smul_eq_mul, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i, z i * (copies R : ℂ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← spray_total π (X i) (hn i), mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by rw [← sum_mul, hz, zero_mul]

end Herm
end
