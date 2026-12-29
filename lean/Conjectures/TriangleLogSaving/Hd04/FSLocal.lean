import Conjectures.TriangleLogSaving.Hd04.FSAffine

open Finset

namespace HD04.FourSieve.Sieve

def Valid (F : ℕ → Finset ℕ) (p : ℕ) : Prop :=
  F p ⊆ range p ∧ (F p).card = 4

noncomputable def weight (p : ℕ) : ℝ := 4 / ((p : ℝ) - 4)

noncomputable def entry (F : ℕ → Finset ℕ) (p j : ℕ) : ℝ :=
  if j ∈ F p then -1 else weight p

noncomputable def value (D : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ D, entry F p (x % p)

noncomputable def coeff (D : Finset ℕ) : ℝ := ∏ p ∈ D, weight p

theorem weight_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 ≤ weight p ∧ weight p ≤ 1 := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have h : (0 : ℝ) < p - 4 := by linarith
  unfold weight
  exact ⟨div_nonneg (by norm_num) h.le, (div_le_one h).mpr (by linarith)⟩

theorem coeff_nonneg (D : Finset ℕ) (hD : ∀ p ∈ D, 9 ≤ p) : 0 ≤ coeff D :=
  prod_nonneg fun p hp => (weight_bounds (hD p hp)).1

theorem abs_entry_le_one {p : ℕ} (hp : 9 ≤ p) (F : ℕ → Finset ℕ) (j : ℕ) :
    |entry F p j| ≤ 1 := by
  unfold entry
  split
  · simp
  · have hw := weight_bounds hp
    rw [abs_of_nonneg hw.1]
    exact hw.2

theorem abs_value_le_one (D : Finset ℕ) (hD : ∀ p ∈ D, 9 ≤ p) (F : ℕ → Finset ℕ) (x : ℕ) :
    |value D F x| ≤ 1 := by
  rw [value, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => abs_entry_le_one (hD p hp) F _

theorem value_good (D : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ)
    (hx : ∀ p ∈ D, x % p ∉ F p) : value D F x = coeff D := by
  refine prod_congr rfl ?_
  intro p hp
  exact ite_eq_right (hx p hp)

/-- A residue indicator has a complete sum determined by the size of its support. -/
theorem sum_four (F : ℕ → Finset ℕ) (p : ℕ) (hF : Valid F p) (a b : ℝ) :
    (∑ j ∈ range p, if j ∈ F p then a else b) =
      4 * a + ((p : ℝ) - 4) * b := by
  have heq : ((range p).filter fun j => j ∈ F p) = F p := by
    ext j
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨hF.1 h, h⟩⟩
  calc
    _ = ∑ j ∈ range p, (b + (if j ∈ F p then a - b else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, heq, sum_const, sum_const, card_range, hF.2,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem entry_sum (F : ℕ → Finset ℕ) (p : ℕ) (hp : 9 ≤ p) (hn : Valid F p) :
    (∑ j ∈ range p, entry F p j) = 0 := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - 4 ≠ 0 := by linarith
  rw [show (∑ j ∈ range p, entry F p j) = _ from sum_four F p hn (-1) (weight p)]
  unfold weight
  field_simp
  ring

theorem entry_sq_sum (F : ℕ → Finset ℕ) (p : ℕ) (hp : 9 ≤ p) (hn : Valid F p) :
    (∑ j ∈ range p, entry F p j * entry F p j) = (p : ℝ) * weight p := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - 4 ≠ 0 := by linarith
  calc
    _ = ∑ j ∈ range p, if j ∈ F p then (1 : ℝ) else weight p ^ 2 := by
      refine sum_congr rfl ?_
      intro j _
      unfold entry
      split <;> ring
    _ = _ := by
      rw [sum_four F p hn]
      unfold weight
      field_simp
      ring

noncomputable def joint (D E : Finset ℕ) (F : ℕ → Finset ℕ) (p j : ℕ) : ℝ :=
  (if p ∈ D then entry F p j else 1) * (if p ∈ E then entry F p j else 1)

theorem value_expand (D U : Finset ℕ) (h : D ⊆ U) (F : ℕ → Finset ℕ) (x : ℕ) :
    value D F x = ∏ p ∈ U, (if p ∈ D then entry F p (x % p) else 1) := by
  calc
    _ = ∏ p ∈ D, (if p ∈ D then entry F p (x % p) else 1) := by
      refine prod_congr rfl ?_
      intro p hp
      exact (ite_eq_left hp).symm
    _ = _ := prod_subset h fun _ _ hp => ite_eq_right hp

theorem value_mul (D E : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ) :
    value D F x * value E F x =
      ∏ p ∈ D ∪ E, joint D E F p (x % p) := by
  unfold joint
  rw [prod_mul_distrib, value_expand D (D ∪ E) subset_union_left,
    value_expand E (D ∪ E) subset_union_right]

theorem joint_off_diag (D E : Finset ℕ) (hne : D ≠ E)
    (F : ℕ → Finset ℕ) (hU : ∀ p ∈ D ∪ E, 9 ≤ p ∧ Valid F p) :
    (∏ p ∈ D ∪ E, ∑ j ∈ range p, joint D E F p j) = 0 := by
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
  rw [← entry_sum F p hp5 hn]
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
theorem pair_full (D E : Finset ℕ) (F : ℕ → Finset ℕ) (a r : ℕ)
    (hU : ∀ p ∈ D ∪ E, p.Prime ∧ 9 ≤ p ∧ ¬ p ∣ r ∧ Valid F p) :
    (∑ i ∈ range (∏ p ∈ D ∪ E, p), value D F (a+r*i) * value E F (a+r*i)) =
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
    simpa [joint, hp] using entry_sq_sum F p hU'.2.1 hU'.2.2.2
  · rw [ite_eq_right h, mul_zero]
    exact joint_off_diag D E h F fun p hp => ⟨(hU p hp).2.1, (hU p hp).2.2.2⟩

end HD04.FourSieve.Sieve
