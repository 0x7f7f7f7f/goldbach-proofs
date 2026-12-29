import Conjectures.TriangleLogSaving.Er04.SieveAffine

open Finset

namespace ER4.Sieve

noncomputable def weight (p : ℕ) : ℝ := 2 / ((p : ℝ) - 2)

noncomputable def entry (n p j : ℕ) : ℝ :=
  if j = 0 ∨ j = n % p then -1 else weight p

noncomputable def value (D : Finset ℕ) (n x : ℕ) : ℝ :=
  ∏ p ∈ D, entry n p (x % p)

noncomputable def coeff (D : Finset ℕ) : ℝ := ∏ p ∈ D, weight p

theorem weight_bounds {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ weight p ∧ weight p ≤ 1 := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h : (0 : ℝ) < p - 2 := by linarith
  unfold weight
  exact ⟨div_nonneg (by norm_num) h.le, (div_le_one h).mpr (by linarith)⟩

theorem coeff_nonneg (D : Finset ℕ) (hD : ∀ p ∈ D, 5 ≤ p) : 0 ≤ coeff D :=
  prod_nonneg fun p hp => (weight_bounds (hD p hp)).1

theorem abs_entry_le_one {p : ℕ} (hp : 5 ≤ p) (n j : ℕ) :
    |entry n p j| ≤ 1 := by
  unfold entry
  split
  · simp
  · have hw := weight_bounds hp
    rw [abs_of_nonneg hw.1]
    exact hw.2

theorem abs_value_le_one (D : Finset ℕ) (hD : ∀ p ∈ D, 5 ≤ p) (n x : ℕ) :
    |value D n x| ≤ 1 := by
  rw [value, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => abs_entry_le_one (hD p hp) n _

theorem value_good (D : Finset ℕ) (n x : ℕ)
    (hx : ∀ p ∈ D, x % p ≠ 0 ∧ x % p ≠ n % p) : value D n x = coeff D := by
  refine prod_congr rfl ?_
  intro p hp
  exact ite_eq_right (not_or_intro (hx p hp).1 (hx p hp).2)

/-- The two forbidden residues are distinct. -/
theorem sum_two (n p : ℕ) (hp : 5 ≤ p) (hn : ¬ p ∣ n) (a b : ℝ) :
    (∑ j ∈ range p, if j = 0 ∨ j = n % p then a else b) =
      2 * a + ((p : ℝ) - 2) * b := by
  have hpos : 0 < p := by omega
  have hne : n % p ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hmem : n % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hpos)
  have h0 : 0 ∈ range p := mem_range.mpr hpos
  calc
    _ = ∑ j ∈ range p,
        (b + (if j = 0 then a - b else 0) + (if j = n % p then a - b else 0)) := by
          refine sum_congr rfl ?_
          intro j _
          by_cases h : j = 0
          · subst j
            simp [Ne.symm hne]
          by_cases h' : j = n % p
          · subst j
            simp [hne]
          simp [h, h']
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, sum_ite_eq', ite_eq_left h0, ite_eq_left hmem]
      ring

theorem entry_sum (n p : ℕ) (hp : 5 ≤ p) (hn : ¬ p ∣ n) :
    (∑ j ∈ range p, entry n p j) = 0 := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - 2 ≠ 0 := by linarith
  rw [show (∑ j ∈ range p, entry n p j) = _ from sum_two n p hp hn (-1) (weight p)]
  unfold weight
  field_simp
  ring

theorem entry_sq_sum (n p : ℕ) (hp : 5 ≤ p) (hn : ¬ p ∣ n) :
    (∑ j ∈ range p, entry n p j * entry n p j) = (p : ℝ) * weight p := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - 2 ≠ 0 := by linarith
  calc
    _ = ∑ j ∈ range p, if j = 0 ∨ j = n % p then (1 : ℝ) else weight p ^ 2 := by
      refine sum_congr rfl ?_
      intro j _
      unfold entry
      split <;> ring
    _ = _ := by
      rw [sum_two n p hp hn]
      unfold weight
      field_simp
      ring

noncomputable def joint (D E : Finset ℕ) (n p j : ℕ) : ℝ :=
  (if p ∈ D then entry n p j else 1) * (if p ∈ E then entry n p j else 1)

theorem value_expand (D U : Finset ℕ) (h : D ⊆ U) (n x : ℕ) :
    value D n x = ∏ p ∈ U, (if p ∈ D then entry n p (x % p) else 1) := by
  calc
    _ = ∏ p ∈ D, (if p ∈ D then entry n p (x % p) else 1) := by
      refine prod_congr rfl ?_
      intro p hp
      exact (ite_eq_left hp).symm
    _ = _ := prod_subset h fun _ _ hp => ite_eq_right hp

theorem value_mul (D E : Finset ℕ) (n x : ℕ) :
    value D n x * value E n x =
      ∏ p ∈ D ∪ E, joint D E n p (x % p) := by
  unfold joint
  rw [prod_mul_distrib, value_expand D (D ∪ E) subset_union_left,
    value_expand E (D ∪ E) subset_union_right]

theorem joint_off_diag (D E : Finset ℕ) (hne : D ≠ E)
    (n : ℕ) (hU : ∀ p ∈ D ∪ E, 5 ≤ p ∧ ¬ p ∣ n) :
    (∏ p ∈ D ∪ E, ∑ j ∈ range p, joint D E n p j) = 0 := by
  have hdiff : ∃ p, ¬ (p ∈ D ↔ p ∈ E) := by
    by_contra! hall
    exact hne (Finset.ext hall)
  obtain ⟨p, hp⟩ := hdiff
  have hmem : p ∈ D ∪ E := by
    rw [mem_union]
    by_cases hd : p ∈ D
    · exact Or.inl hd
    · right
      by_contra he
      exact hp (iff_of_false hd he)
  apply prod_eq_zero hmem
  obtain ⟨hp5, hn⟩ := hU p hmem
  rw [← entry_sum n p hp5 hn]
  refine sum_congr rfl ?_
  intro j _
  by_cases hd : p ∈ D
  · have he : p ∉ E := fun he => hp (iff_of_true hd he)
    simp [joint, hd, he]
  · have he : p ∈ E := by
      by_contra he
      exact hp (iff_of_false hd he)
    simp [joint, hd, he]

/-- On a complete period two distinct products have zero correlation.
The diagonal gives the local weight product. -/
theorem pair_full (D E : Finset ℕ) (n a r : ℕ)
    (hU : ∀ p ∈ D ∪ E, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ r ∧ ¬ p ∣ n) :
    (∑ i ∈ range (∏ p ∈ D ∪ E, p), value D n (a+r*i) * value E n (a+r*i)) =
      ((∏ p ∈ D ∪ E, p : ℕ) : ℝ) * (if D = E then coeff D else 0) := by
  simp_rw [value_mul]
  rw [sum_full (D ∪ E) a r (fun p hp => (hU p hp).1)
    (fun p hp => (hU p hp).2.2.1)]
  by_cases h : D = E
  · subst E
    rw [union_idempotent, ite_eq_left rfl, Nat.cast_prod, coeff, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro p hp
    have hU' := hU p (mem_union.mpr (Or.inl hp))
    simpa [joint, hp] using entry_sq_sum n p hU'.2.1 hU'.2.2.2
  · rw [ite_eq_right h, mul_zero]
    exact joint_off_diag D E h n fun p hp => ⟨(hU p hp).2.1, (hU p hp).2.2.2⟩

end ER4.Sieve
