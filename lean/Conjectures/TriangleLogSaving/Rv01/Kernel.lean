import Conjectures.TriangleLogSaving.Rv01.KernelError
import Conjectures.TriangleLogSaving.SM12.Oscillation

/-! From characteristic-function residuals to logarithmic moments. -/
noncomputable section
namespace TriangleRv01
namespace LogKernel
open MeasureTheory Filter Set
open PrimeRows (X μ)
open Many (Tune)

variable {c : Case} {r : Rule} {j : ℕ} {z w : ℂ}

lemma coeff (hc : c.Legal) (hv : c.valid r) :
    (∑ i ∈ Finset.range r.n, |r.coeff i|) ≤ c.H := by
  have hp : 1 ≤ (c.p : ℝ) := by exact_mod_cast hc.prime.pos
  have hx : 1 ≤ c.b.x := by linarith [c.b.large]
  refine hv.2.trans ((div_le_self ?_ hp).trans ?_)
  · unfold Osc.Base.w; positivity
  · rw [hc.scale,Osc.Base.w,Osc.Base.w]
    exact zpow_le_zpow_right₀ hx (by decide)

lemma residual_error (hc : c.Legal) (hv : c.valid r) (hH : 1000000 ≤ c.H)
    (f g : ℝ → ℂ) (hb : ∀ a ∈ Icc (0:ℝ) (3/5), ‖f a - g a‖ ≤ tiny c.H 989) :
    ‖r.residual c.actual f - r.residual c.actual g‖ ≤ tiny c.H 987 := by
  have h1 : 1 ≤ c.H := by linarith
  have h2 : 2 ≤ c.H := by linarith
  have h : ‖∑ i ∈ Finset.range r.n, (r.coeff i • f (r.atNode i) -
      r.coeff i • g (r.atNode i))‖ ≤ tiny c.H 988 := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range r.n, |r.coeff i| * tiny c.H 989 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← smul_sub,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb _ (hv.1 i hi)) (abs_nonneg _)
      _ ≤ c.H^1 * tiny c.H 989 := by
        rw [←Finset.sum_mul,pow_one]
        exact mul_le_mul_of_nonneg_right (coeff hc hv) (tiny_nn h1 _)
      _ ≤ _ := pay h1 (by decide)
  rw [Rule.residual,Rule.residual,sub_sub_sub_comm,←Finset.sum_sub_distrib]
  exact (norm_sub_le ..).trans ((add_le_add (hb _ ⟨hc.actual_pos.le,hc.actual_le⟩) h).trans
    (tiny_sum h2 (by decide) (by decide)))

lemma probe_error (hd : Decay) (hc : c.Legal) (hv : c.valid r) (hH : 1000000 ≤ c.H)
    (hr : c.Regular) (hj : j < c.K) (d : Tune) (hz : z ∈ c.sheetAt j)
    (hw : w ∈ c.sheetAt j) (pair : Bool) :
    ‖probe c r d z w lg (second pair lg) -
      probe c r d z w (smooth (cut c.H)) (second pair (smooth (cut c.H)))‖ ≤ tiny c.H 987 := by
  refine residual_error hc hv hH _ _ ?_
  intro a ha
  dsimp only [delta]
  rw [sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ?_
  have h2 : 2 ≤ c.H := by linarith
  have h (q : ℕ) (hq : c.adjacent q) := avg_diff hd hH hr hj hq d ha hz hw pair
  exact (add_le_add (h c.p (Or.inl rfl)) (h (c.p-1) (Or.inr rfl))).trans
    (tiny_sum h2 (by decide) (by decide))

lemma probe_moment (c : Case) (r : Rule) (d : Tune) (z w : ℂ) (pair : Bool) :
    probe c r d z w lg (second pair lg) =
      Complex.ofReal (r.residual c.actual (c.momentGap d z w pair)) := by
  have h (q : ℕ) (a : ℝ) :
      avg c d z w q a lg (second pair lg) = (c.moment q d z w pair a : ℂ) := by
    unfold avg Case.moment
    rw [←integral_complex_ofReal]
    cases pair <;> simp [lg, second, test_zero]
  simp only [probe,Rule.residual,delta,Case.momentGap,h,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]

lemma combine {x : ℝ} {y : ℂ} {H : ℝ} (h : 2 ≤ H)
    (he : ‖Complex.ofReal x - y‖ ≤ tiny H 987)
    (ht : ‖y‖ ≤ tiny H 9996) : |x| ≤ tiny H 600 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact (norm_le_norm_sub_add (Complex.ofReal x) y).trans ((add_le_add he ht).trans
    (tiny_sum h (by decide) (by decide)))

lemma of_decay (hd : Decay) : KernelGoal := by
  refine (EventuallyFor.log 1000000).imp ?_
  intro c hc hH hr r hv hb j hj d z hz w hw pair
  have hj' : j < c.K := by have := hj.2;omega
  have he := probe_error hd hc hv hH hr hj' d hz hw pair
  have ht := transfer c r d z w pair hH (hb j hj d z hz w hw)
  have h2 : 2 ≤ c.H := by linarith
  rw [probe_moment] at he
  exact combine h2 he ht

end LogKernel

theorem kernel : KernelGoal := by
  apply LogKernel.of_decay
  intro s
  simpa only [LogKernel.circle,LogKernel.ray,add_zero,zero_mul,
    zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_sq (Real.exp_pos s).le] using
    Mesh12.phase_decay (Real.exp s) 0 0

end TriangleRv01
end
