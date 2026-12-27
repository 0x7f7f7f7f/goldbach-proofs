import Conjectures.TriangleLogSaving.Ze02.Fold.Reflection

noncomputable section
open MeasureTheory Set

namespace GridStability.Fold

/-- The part of one period coming from the original closed interval. -/
def retained (D : ℝ → ℂ) (L x : ℝ) : ℂ :=
  ∑' k : ℤ, (D (x + 2*k) - outside D L (x + 2*k))

private lemma term_zero {D : ℝ → ℂ} {L y : ℝ} (hy : L < |y|) :
    D y - outside D L y = 0 := by
  rw [outside, indicator_of_mem (show y ∈ {t : ℝ | L < |t|} from hy), sub_self]

private lemma term_full {D : ℝ → ℂ} {L y : ℝ} (hy : |y| ≤ L) :
    D y - outside D L y = D y := by
  rw [outside, indicator_of_notMem (show y ∉ {t : ℝ | L < |t|} from not_lt.mpr hy), sub_zero]

/-- In the open half-period, the interval of radius one retains only the central term. -/
theorem one_term (D : ℝ → ℂ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    retained D 1 x = D x := by
  obtain ⟨hx0, hx1⟩ := hx
  unfold retained
  rw [tsum_eq_single 0]
  · rw [Int.cast_zero, mul_zero, add_zero, term_full (show |x| ≤ 1 by rw [abs_of_pos hx0]; exact hx1.le)]
  · intro k hk
    apply term_zero
    rcases lt_or_gt_of_ne hk with h | h
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [neg_le_abs (x + 2*(k:ℝ))]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [le_abs_self (x + 2*(k:ℝ))]

/-- Enlarging the radius to two includes exactly one translated term. -/
theorem two_terms (D : ℝ → ℂ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    retained D 2 x = D x + D (x-2) := by
  obtain ⟨hx0, hx1⟩ := hx
  have hz (k : ℤ) (hk : k ∉ ({0, -1} : Finset ℤ)) :
      D (x + 2*k) - outside D 2 (x + 2*k) = 0 := by
    apply term_zero
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases show k ≤ -2 ∨ 1 ≤ k by omega with h | h
    · have hk' : (k : ℝ) ≤ -2 := by exact_mod_cast h
      linarith [neg_le_abs (x + 2*(k:ℝ))]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith [le_abs_self (x + 2*(k:ℝ))]
  have h0 : |x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |x - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [retained, tsum_eq_sum hz, Finset.sum_insert (by simp), Finset.sum_singleton,
    Int.cast_zero, mul_zero, add_zero, Int.cast_neg, Int.cast_one,
    show x + 2 * -1 = x - 2 by ring, term_full h0, term_full h1]

/-- On the half-interval both periodizations are summable almost everywhere.
Endpoint identities are not needed. -/
theorem retained_ae {D : ℝ → ℂ} (hi : Integrable D) {L : ℝ} {f : ℝ → ℂ}
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, retained D L x = f x) :
    f =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun x => wrap D x - wrap (outside D L) x := by
  have hsub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hopen : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), x ∈ Ioo (0:ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hopen,
    ae_restrict_of_ae_restrict_of_subset hsub (Wrap.period_summable hi),
    ae_restrict_of_ae_restrict_of_subset hsub (Wrap.period_summable (outside_integrable hi L))]
    with x hx hs ht
  rw [← hf x hx, retained, hs.tsum_sub ht]
  rfl

end GridStability.Fold
