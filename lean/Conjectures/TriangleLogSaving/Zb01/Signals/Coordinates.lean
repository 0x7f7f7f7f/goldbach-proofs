import Conjectures.TriangleLogSaving.Zb01.Basic

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate
namespace ZeroWindow.Signals

private lemma phase_conjugate (y x : ℝ) : conj (phase y x) = phase (-y) x := by
  simp [phase, ← Complex.exp_conj]

private lemma coord_conjugate (y : ℝ) (j : ℕ) (x : ℝ) :
    conj (Complex.I^j * (x : ℂ)^j * phase y x) =
      (-Complex.I)^j * (x : ℂ)^j * phase (-y) x := by
  rw [map_mul, map_mul, map_pow, map_pow, Complex.conj_I, Complex.conj_ofReal,
    phase_conjugate]

lemma coord_cont (y : ℝ) (j : ℕ) : Continuous (coord y j) := by
  unfold coord phase
  fun_prop

lemma coord_sym (y : ℝ) (j : ℕ) : sym (coord y j) := by
  intro x
  have he : phase y (-x) = phase (-y) x := by simp [phase]
  rw [coord, coord, ← Complex.conj_re (Complex.I^j * (x : ℂ)^j * phase y x),
    coord_conjugate, he, Complex.ofReal_neg, ← mul_pow, ← mul_pow, mul_neg, neg_mul]

def powerPhase (y : ℝ) (j : ℕ) (x : ℝ) : ℂ := (x : ℂ)^j * phase y x

/- The real coordinate has two terms even when their shift eigenvalues coincide. -/
lemma coord_pair (y : ℝ) (j : ℕ) :
    (fun x => (coord y j x : ℂ)) =
      (Complex.I^j / 2) • powerPhase y j + ((-Complex.I)^j / 2) • powerPhase (-y) j := by
  funext x
  rw [coord, Complex.re_eq_add_conj, coord_conjugate]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerPhase]
  ring

private lemma coord_bound (y : ℝ) (j : ℕ) (x : ℝ) : |coord y j x| ≤ |x|^j := by
  unfold coord
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [phase, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]

theorem test_cont {S : Finset ℝ} (c : Index S → ℝ) : Continuous (test c) := by
  unfold test
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (coord_cont i.1.val i.2.val)

theorem test_sym {S : Finset ℝ} (c : Index S → ℝ) : sym (test c) := by
  intro x
  unfold test
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (coord_sym i.1.val i.2.val x)

/- Linearity with respect to any fixed weight and measure, before taking absolute values. -/
lemma weighted_test {S : Finset ℝ} (c : Index S → ℝ) {w : ℝ → ℝ} {ν : Measure ℝ}
    (hi : ∀ i : Index S, Integrable (fun x => w x * coord i.1.val i.2.val x) ν) :
    Integrable (fun x => w x * test c x) ν ∧
    (∫ x, w x * test c x ∂ν) =
      ∑ i, c i * ∫ x, w x * coord i.1.val i.2.val x ∂ν := by
  let F (i : Index S) (x : ℝ) := c i * (w x * coord i.1.val i.2.val x)
  have hF (i : Index S) : Integrable (F i) ν := (hi i).const_mul (c i)
  have he : (fun x => w x * test c x) = fun x => ∑ i, F i x := by
    funext x
    rw [test, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hF i), ?_⟩
  rw [integral_finsetSum _ (f := F) (fun i _ => hF i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private lemma coord_weight_int {α : ℝ} (ha : 0 < α) (b y : ℝ) (j : ℕ) :
    IntegrableOn (fun x => Real.exp (-α*(x+b)) * coord y j x) (Ici (-b)) := by
  have hc : Continuous (fun x => Real.exp (-α*(x+b)) * coord y j x) :=
    Continuous.mul (by fun_prop) (coord_cont y j)
  have hp : IntegrableOn (fun x : ℝ => x^j * Real.exp (-α*x)) (Ioi 0) := by
    have hj : -1 < (j : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg j)
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hj zero_lt_one ha
  have hpos : IntegrableOn (fun x => Real.exp (-α*(x+b)) * coord y j x) (Ioi 0) := by
    refine (hp.integrable.const_mul (Real.exp (-α*b))).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have h := coord_bound y j x
    rw [abs_of_pos hx'] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
    rw [mul_add, Real.exp_add]
    ring
  refine ((hc.integrableOn_Icc (a := -b) (b := 0)).union hpos).mono_set ?_
  intro x hx
  rcases le_or_gt x 0 with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

theorem test_tail_int {S : Finset ℝ} (c : Index S → ℝ) {α : ℝ}
    (ha : 0 < α) (b : ℝ) : IntegrableOn (tail (test c) α b) (Ici (-b)) := by
  have hi := (weighted_test c (w := fun x => Real.exp (-α*(x+b)))
    (ν := volume.restrict (Ici (-b))) (fun i => coord_weight_int ha b i.1.val i.2.val)).1
  unfold IntegrableOn tail
  simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using! hi.abs

end ZeroWindow.Signals
