import Conjectures.TriangleLogSaving.Ek01.CubeDiv

open Finset

noncomputable section
namespace EK01.Cube

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Only complete multiples of the distinguished pair contribute to the cutoff. -/
theorem complete_sum {n t C : ℕ} (ht : 0 < t) (hC : 1 < C)
    (hc : t.Coprime C) (hm : μ t = 1)
    (hsmall : ∀ x ∈ (t*C).divisors, ¬ t ∣ x → x^16 ≤ n) :
    (∑ x ∈ (t*C).divisors.filter (fun x => x^16 ≤ n), (μ x : ℝ)) =
      ∑ k ∈ C.divisors.filter (fun k => (t*k)^16 ≤ n), (μ k : ℝ) := by
  let R := (t*C).divisors.filter (fun x => x^16 ≤ n)
  have h1 : R.filter (fun x => ¬ t ∣ x) =
      (t*C).divisors.filter (fun x => ¬ t ∣ x) := by
    ext x
    simp only [R, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hsmall x h.1 h.2⟩,h.2⟩⟩
  have h2 : R.filter (fun x => t ∣ x) =
      (C.divisors.filter (fun k => (t*k)^16 ≤ n)).image (fun k => t*k) := by
    dsimp only [R]
    rw [filter_comm, divisible_part (by omega) ht, filter_image]
  have hs := sum_filter_add_sum_filter_not R (fun x => t ∣ x) (fun x => (μ x : ℝ))
  rw [h1, mu_omitting hC ht hc, add_zero, h2, sum_image] at hs
  · refine hs.symm.trans (sum_congr rfl ?_)
    intro k hk
    have hk' := hc.of_dvd_right (Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)
    rw [isMultiplicative_moebius.map_mul_of_coprime hk',hm,one_mul]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht h

/-- Dropping one redundant copy of 5 preserves every squarefree divisor. -/
private theorem drop_five {k m : ℕ} (hs : Squarefree k) (hm : 5 ∣ m)
    (h : k ∣ m*5) : k ∣ m := by
  have hp : Nat.Prime 5 := by decide
  by_cases hk : 5 ∣ k
  · obtain ⟨u,rfl⟩ := hk
    obtain ⟨v,rfl⟩ := hm
    have hn : ¬ 5 ∣ u :=
      fun hw => Nat.squarefree_iff_prime_squarefree.mp hs 5 hp (Nat.mul_dvd_mul_left 5 hw)
    rw [mul_assoc] at h
    have he := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
    exact Nat.mul_dvd_mul_left _ ((hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right he)
  exact (hp.coprime_iff_not_dvd.mpr hk).symm.dvd_of_dvd_mul_right h

private theorem small_divisor {k m : ℕ} (hm : m = 35 ∨ m = 105)
    (hk : k ∣ m) (hne : k ≠ 105) : k ≤ 35 := by
  rcases hm with rfl|rfl
  · exact Nat.le_of_dvd (by decide) hk
  obtain ⟨j,hj⟩ := hk
  have hj3 : 3 ≤ j := by
    by_contra! h
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    all_goals omega
  have := Nat.mul_le_mul_left k hj3
  omega

/-- The effective small factors are the divisors of 35 or the proper divisors of 105. -/
theorem truncated_sum {n t C m : ℕ} (hm : m = 35 ∨ m = 105) (hC : 0 < C)
    (hl : (35*t)^16 ≤ n) (hu : n < (105*t)^16)
    (he : ∀ k : ℕ, 0 < k → k ≤ 105 → (k ∣ C ↔ k ∣ m*5)) :
    (∑ k ∈ C.divisors.filter (fun k => (t*k)^16 ≤ n), (μ k : ℝ)) =
      ∑ k ∈ m.divisors.erase 105, (μ k : ℝ) := by
  symm
  refine sum_subset ?_ ?_
  · intro k hk
    obtain ⟨hne,hd⟩ := mem_erase.mp hk
    have hk35 := small_divisor hm (Nat.dvd_of_mem_divisors hd) hne
    have hkC := (he k (Nat.pos_of_mem_divisors hd) (by omega)).mpr
      (dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) _)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkC,hC.ne'⟩,?_⟩
    rw [mul_comm]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right t hk35) 16).trans hl
  · intro k hk hne
    obtain ⟨hd,hcut⟩ := mem_filter.mp hk
    have hk105 : k < 105 := by
      by_contra! h
      rw [mul_comm] at hcut
      exact hu.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_right t h) 16).trans hcut)
    have hc := (he k (Nat.pos_of_mem_divisors hd) hk105.le).mp (Nat.dvd_of_mem_divisors hd)
    have hn : ¬ Squarefree k := by
      intro hs
      have hf : 5 ∣ m := by rcases hm with rfl|rfl <;> decide
      exact hne (mem_erase.mpr ⟨hk105.ne,Nat.mem_divisors.mpr
        ⟨drop_five hs hf hc,by omega⟩⟩)
    rw [moebius_eq_zero_of_not_squarefree hn,Int.cast_zero]

theorem small_35 : (∑ k ∈ (35:ℕ).divisors.erase 105, (μ k : ℝ)) = 0 := by
  have h : 105 ∉ (35:ℕ).divisors := by rw [Nat.mem_divisors]; decide
  rw [erase_eq_of_notMem h, mu_zero (by decide)]

theorem small_105 : (∑ k ∈ (105:ℕ).divisors.erase 105, (μ k : ℝ)) = 1 := by
  have hm : μ 105 = -1 := by
    rw [show (105 : ℕ) = 3*(5*7) by decide,
      isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 (5*7)),
      isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 5 7),
      moebius_apply_prime (by decide : Nat.Prime 3),moebius_apply_prime (by decide : Nat.Prime 5),
      moebius_apply_prime (by decide : Nat.Prime 7)]
    decide
  have hx : 105 ∈ (105:ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩
  rw [sum_erase_eq_sub hx, mu_zero (by decide), hm, Int.cast_neg, Int.cast_one,
    zero_sub, neg_neg]

end EK01.Cube
