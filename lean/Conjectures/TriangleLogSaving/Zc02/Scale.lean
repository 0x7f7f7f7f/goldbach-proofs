import Conjectures.TriangleLogSaving.Zc02.Smooth

open MeasureTheory
noncomputable section
namespace ZDensityWindow

private lemma scale_moment (r : ℝ → ℝ) {b : ℝ} (hb : 0 < b) (y : ℝ) (j : ℕ) :
    J (fun x => r (x/b) / b) y j = (b : ℂ)^j * J r (b*y) j := by
  let F := fun x : ℝ => (x : ℂ)^j * Complex.exp (Complex.I * (b*y*x : ℝ)) * r x
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  calc
    _ = ((b : ℂ)^j / b) * ∫ x : ℝ, F (x/b) := by
      rw [J, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      have he : b * y * (x/b) = y * x := by field_simp
      simp only [F, he, Complex.ofReal_div, div_pow]
      field_simp
    _ = _ := by
      rw [Measure.integral_comp_div, abs_of_pos hb, Complex.real_smul]
      change _ = (b : ℂ)^j * ∫ x : ℝ, F x
      field_simp

theorem scaled : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g R M b : ℝ) (Z : Finset ℝ), 0 ≤ R → 0 ≤ M → 0 < b →
    (∀ y ∈ Z, 0 < y) → g ∈ Z → 0 < mu g →
    Can (b*g) R M (fun y => wanted Z g (y/b)) →
    ∃ f : ℝ → ℝ, smooth f ∧ sym f ∧ box f (b*(R+1)) ∧
      (∀ x, |f x| ≤ C*M/b) ∧ J f g 0 = 1 ∧
      ∀ y ∈ Z.erase g, ∀ j : ℕ, j < mu y → J f y j = 0 := by
  obtain ⟨C,hC,hs⟩ := synth
  refine ⟨C,hC,?_⟩
  intro g R M b Z hR hM hb _ hg hmu hc
  have hm (y : ℝ) : b*y/b = y := by field_simp
  have hn (y : ℝ) (hy : y ∈ Z) : mu y ≤ wanted Z g (-(b*y)/b) := by
    rw [neg_div, hm, wanted, neg_neg, ite_eq_left hy]
    exact Nat.le_add_left _ _
  obtain ⟨r,hr,he,hoff,hbound,hg1,hz⟩ :=
    hs (b*g) R M (fun y => wanted Z g (y/b)) hR hM hc (hmu.trans_le (hn g hg))
  refine ⟨fun x => r (x/b)/b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact ((hr l).comp (contDiff_id.div_const b)).div_const b
  · intro x
    change r (-x/b)/b = r (x/b)/b
    rw [neg_div, he]
  · intro x hx
    have hx' : R+1 < |x/b| := by
      rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb, mul_comm]
      exact hx
    change r (x/b)/b = 0
    rw [hoff _ hx', zero_div]
  · intro x
    rw [abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right (hbound _) hb.le
  · rw [scale_moment r hb, hg1, pow_zero, one_mul]
  · intro y hy j hj
    have hp : mu y ≤ wanted Z g (b*y/b) := by
      rw [hm, wanted, ite_eq_left hy]
      exact Nat.le_add_right _ _
    rw [scale_moment r hb, hz _ j (hj.trans_le hp)
      (hj.trans_le (hn y (Finset.mem_of_mem_erase hy))), mul_zero]

end ZDensityWindow
