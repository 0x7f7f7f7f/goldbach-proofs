import Conjectures.TriangleLogSaving.Er04.SievePeriod

open Finset

namespace ER4
namespace Sieve

def family (P : Finset ℕ) (T : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun D => (∏ p ∈ D, p) ≤ T

theorem mem_family {P D : Finset ℕ} {T : ℕ} :
    D ∈ family P T ↔ D ⊆ P ∧ (∏ p ∈ D, p) ≤ T := by
  simp only [family, mem_filter, mem_powerset]

theorem sum_coeff (P : Finset ℕ) (T : ℕ) :
    (∑ D ∈ family P T, coeff D) = H P T := rfl

/-- Index each product by its positive integer modulus. -/
theorem card_family (P : Finset ℕ) (T : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (family P T).card ≤ T := by
  let m := fun D : Finset ℕ => ∏ p ∈ D, p
  have hpr (D : Finset ℕ) (hD : D ∈ family P T) : ∀ p ∈ D, p.Prime :=
    fun p hp => hP p ((mem_family.mp hD).1 hp)
  have hmaps : Set.MapsTo m ↑(family P T) ↑(Icc 1 T) := by
    intro D hD
    exact mem_Icc.mpr ⟨modulus_pos D (hpr D hD), (mem_family.mp hD).2⟩
  have hinj : Set.InjOn m ↑(family P T) := by
    intro D hD E hE he
    calc
      D = (m D).primeFactors := (Nat.primeFactors_prod (hpr D hD)).symm
      _ = (m E).primeFactors := congrArg Nat.primeFactors he
      _ = E := Nat.primeFactors_prod (hpr E hE)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card_of_injOn m hmaps hinj

theorem square_expand (M : ℕ) (A : Finset (Finset ℕ)) (f : ℕ → Finset ℕ → ℝ) :
    (∑ i ∈ range M, (∑ D ∈ A, f i D)^2) =
      ∑ D ∈ A, ∑ E ∈ A, ∑ i ∈ range M, f i D * f i E := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem main_sum (P : Finset ℕ) (T M : ℕ) :
    (∑ D ∈ family P T, ∑ E ∈ family P T,
      ((M : ℝ) * (if D = E then coeff D else 0) + (T : ℝ)^2)) =
      (M : ℝ) * H P T + ((family P T).card : ℝ)^2 * (T : ℝ)^2 := by
  calc
    _ = ∑ D ∈ family P T,
        ((M : ℝ) * coeff D + ((family P T).card : ℝ) * (T : ℝ)^2) := by
      refine sum_congr rfl ?_
      intro D hD
      rw [sum_add_distrib, ← Finset.mul_sum, sum_ite_eq, ite_eq_left hD, sum_const,
        nsmul_eq_mul]
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_coeff, sum_const, nsmul_eq_mul]
      ring

/-- Sum the period bound over every pair of admissible products. -/
theorem moment_le (T : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (r n a : ℕ) (hrn : ∀ p ∈ P, ¬ p ∣ r ∧ ¬ p ∣ n) (M : ℕ) :
    (∑ i ∈ range M, (∑ D ∈ family P T, value D n (a+r*i))^2) ≤
      (M : ℝ) * H P T + (T : ℝ)^4 := by
  have hcard : ((family P T).card : ℝ) ≤ T := by
    exact_mod_cast card_family P T fun p hp => (hP p hp).1
  rw [square_expand M (family P T) (fun i D => value D n (a+r*i))]
  calc
    _ ≤ ∑ D ∈ family P T, ∑ E ∈ family P T,
        ((M : ℝ) * (if D = E then coeff D else 0) + (T : ℝ)^2) := by
      refine sum_le_sum fun D hD => sum_le_sum fun E hE => ?_
      obtain ⟨hDP, hd⟩ := mem_family.mp hD
      obtain ⟨hEP, he⟩ := mem_family.mp hE
      apply pair_partial T D E hd he n a r M
      intro p hp
      have hpP : p ∈ P := (mem_union.mp hp).elim (fun h => hDP h) (fun h => hEP h)
      exact ⟨(hP p hpP).1, (hP p hpP).2, hrn p hpP⟩
    _ ≤ _ := by
      rw [main_sum]
      refine add_le_add (le_refl _) ?_
      calc
        _ ≤ (T : ℝ)^2 * (T : ℝ)^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg _)
        _ = _ := by ring

/-- At every sifted index, all the factors take their positive weights. -/
theorem sieve_sharp (T : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (r n a : ℕ) (hrn : ∀ p ∈ P, ¬ p ∣ r ∧ ¬ p ∣ n) (M : ℕ)
    (S : Finset ℕ) (hS : S ⊆ range M)
    (hs : ∀ i ∈ S, ∀ p ∈ P, (a+r*i) % p ≠ 0 ∧ (a+r*i) % p ≠ n % p) :
    (S.card : ℝ) * (H P T)^2 ≤ (M : ℝ) * H P T + (T : ℝ)^4 := by
  calc
    _ = ∑ _i ∈ S, (H P T)^2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ S, (∑ D ∈ family P T, value D n (a+r*i))^2 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← sum_coeff]
      apply congrArg (fun x : ℝ => x^2)
      refine sum_congr rfl ?_
      intro D hD
      exact (value_good D n (a+r*i) fun p hp => hs i hi p ((mem_family.mp hD).1 hp)).symm
    _ ≤ ∑ i ∈ range M, (∑ D ∈ family P T, value D n (a+r*i))^2 :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
    _ ≤ _ := moment_le T P hP r n a hrn M

end Sieve

/-- A two-residue upper bound sieve for a finite affine progression. -/
theorem sieve_card (T : ℕ) (hT : 1 ≤ T) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (r n a : ℕ) (hrn : ∀ p ∈ P, ¬ p ∣ r ∧ ¬ p ∣ n) (M : ℕ)
    (S : Finset ℕ) (hS : S ⊆ Finset.range M)
    (hs : ∀ i ∈ S, ∀ p ∈ P, (a+r*i) % p ≠ 0 ∧ (a+r*i) % p ≠ n % p) :
    (S.card : ℝ) * (H P T)^2 ≤ (M : ℝ) * H P T + 4 * (T : ℝ)^4 := by
  have hpos : (0 : ℝ) < T := by exact_mod_cast Nat.lt_of_succ_le hT
  refine (Sieve.sieve_sharp T P hP r n a hrn M S hS hs).trans (add_le_add (le_refl _) ?_)
  linarith [pow_pos hpos 4]

end ER4
