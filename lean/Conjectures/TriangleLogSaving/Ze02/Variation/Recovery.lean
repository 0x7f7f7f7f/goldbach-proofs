import Conjectures.TriangleLogSaving.Ze02.Variation.Endpoint
import Conjectures.TriangleLogSaving.Ze02.Wrap.Result
import Conjectures.TriangleLogSaving.Ze02.Recover.Result
import Conjectures.TriangleLogSaving.Ze02.Chirp.Result

noncomputable section
open Set MeasureTheory HalfLog Real
open scoped FourierTransform
namespace GridStability

theorem continuous_spectrum {D : ℝ → ℂ} (hi : Integrable D) : Continuous (spectrum D) := by
  have h : Continuous (𝓕 D) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have he : spectrum D = fun u : ℝ => 𝓕 D (u/2) := by
    funext u
    rw [Real.fourier_real_eq_integral_exp_smul, spectrum]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_eq_mul]
    push_cast
    congr 2
    ring
  rw [he]
  exact h.comp (by fun_prop : Continuous (fun x : ℝ => x/2))

theorem spectrum_bound (D : ℝ → ℂ) (u : ℝ) :
    ‖spectrum D u‖ ≤ ∫ x : ℝ, ‖D x‖ := by
  unfold spectrum
  apply (norm_integral_le_integral_norm _).trans_eq
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma value_from_frequency {W : ℝ → ℝ} {D : ℝ → ℂ} {r : ℝ}
    (hv : spectrum D (exp (2*r)) = (π:ℂ)*Complex.I*exp (r/2)*W r) :
    exp (r/2)*|W r| ≤ ∫ x : ℝ, ‖D x‖ := by
  have h := spectrum_bound D (exp (2*r))
  rw [hv, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg pi_pos.le, Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_real, Real.norm_eq_abs, mul_assoc] at h
  exact (le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three])).trans h

private lemma integer_readings {D : ℝ → ℂ} {W : ℝ → ℝ} {C δ : ℝ}
    (hs : ∀ n : ℕ, 1 ≤ n → |W (node n)| ≤ C*δ)
    (hv : ∀ r : ℝ, spectrum D (exp (2*r)) = (π:ℂ)*Complex.I*exp (r/2)*W r)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖spectrum D n‖ ≤ π*C*n*δ := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : exp (2 * node n) = n := by
    rw [node, mul_div_cancel₀ _ two_ne_zero, exp_log (zero_lt_one.trans_le hn₁)]
  have hlo : 0 ≤ node n := div_nonneg (log_nonneg hn₁) two_pos.le
  have hle : exp (node n/2) ≤ n := (exp_le_exp.mpr (by linarith : node n/2 ≤ 2*node n)).trans_eq hm
  have hh := hv (node n)
  rw [hm] at hh
  rw [hh, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg pi_pos.le, Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hle pi_pos.le) (hs n hn)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- A measured profile with the square-root inversion law is controlled
   by its half-log readings. The constants are uniform in the profile. -/
theorem profile_estimate {C : ℝ} (hc : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ W, envelope W C → dual (profile W) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∀ n : ℕ, 1 ≤ n → |W (node n)| ≤ C*δ) →
      ∀ r : ℝ, exp (r/2) * |W r| ≤ M * δ^((1:ℝ)/38) := by
  obtain ⟨B, hB, arch⟩ := chirp_bounds C hc
  let A := max B (π*C)
  have ha : B ≤ A := le_max_left _ _
  obtain ⟨K, hK, hh⟩ := small_wrap A (hB.trans_le ha)
  refine ⟨500*(K+B), by positivity, ?_⟩
  intro W hw hd δ hδ hu hs r
  have h := arch W hw
  have hi := h.integrable hd
  have hint (x : ℝ) : Integrable (Recover.signal W x) :=
    pulse_int hc hw (z := x) (by simp)
  obtain ⟨hneg, hv⟩ := read_spectrum hw.1.continuous hint hi (h.ftc hi)
  have hz : EqOn (spectrum (deriv (profile W))) (fun _ => 0) (Iio 0) := fun u h => hneg u h
  have hz' := hz.closure (continuous_spectrum hi) continuous_const
  rw [closure_Iio] at hz'
  have he : errorMass (profile W) ≤ K * δ^((1:ℝ)/19) := by
    apply hh _ hi h.twice _ _ (fun _ ht => hz' ht) δ hδ hu
    · intro n hn
      exact (integer_readings hs hv hn).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Nat.cast_nonneg n)) hδ.le)
    · exact fun x hx => (h.first x hx).trans (mul_le_mul_of_nonneg_right ha (by positivity))
    · exact fun x hx => (h.second x hx).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  refine (value_from_frequency (hv r)).trans (inverse_estimate h hd hB
    (by positivity) (rpow_le_one hδ.le hu (by norm_num)) hK ?_)
  rw [← Real.rpow_mul_natCast hδ.le, show (1:ℝ)/38 * ((2:ℕ):ℝ) = 1/19 by norm_num]
  exact he

end GridStability
