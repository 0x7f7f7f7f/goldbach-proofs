import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierCore

noncomputable section
open scoped Classical
open Filter Topology ACG EIC
namespace AQ.Walk


def tilted (t : Ang) : Matrix Node Node ℂ :=
  Matrix.of fun i j => (flow i j : ℂ) * psi t (wtL j.val)

theorem tilted_dom (t : Ang) : Dom flow (tilted t) := by
  intro i j
  simp only [tilted, Matrix.of_apply, norm_mul, norm_psi, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (stochastic.nn i j), le_refl]

theorem tilted_entry (t : Ang) (i j : Node) :
    tilted t i j = twist t i j * (u j : ℂ) / ((R : ℂ) * u i) := by
  simp only [tilted, flow, normMat, Matrix.of_apply, graph, twist, Complex.ofReal_div,
    Complex.ofReal_mul]
  ring

theorem tilted_power (t : Ang) (n : ℕ) (i j : Node) :
    (tilted t ^ n) i j = (twist t ^ n) i j * (u j : ℂ) / (↑(R ^ n) * (u i : ℂ)) := by
  have hn : (u i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (u_pos i).ne'
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j
    · subst j
      simp [hn]
    · simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, Complex.ofReal_mul, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih i k hn, tilted_entry]
    have hk := Complex.ofReal_ne_zero.mpr (u_pos k).ne'
    have hr := Complex.ofReal_ne_zero.mpr rad_pos.ne'
    have hp := Complex.ofReal_ne_zero.mpr (pow_pos rad_pos n).ne'
    field_simp

theorem tilted_trace (t : Ang) (n : ℕ) :
    (Matrix.trace (tilted t ^ n)).re = (Matrix.trace (twist t ^ n)).re / R ^ n := by
  rw [← Complex.div_ofReal_re]
  congr 1
  change (∑ i, (tilted t ^ n) i i) = (∑ i, (twist t ^ n) i i) / _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tilted_power, mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr (u_pos i).ne')]

theorem ang_smul (x : Ang) (a : L) (c : ℝ) : ang (c • x) a = c * ang x a := by
  simp only [ang, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem psi_scale (x : Ang) (a : L) (n : ℕ) :
    psi (scale n • x) a = Complex.exp (s n * ((ang x a : ℂ) * Complex.I)) := by
  change Complex.exp (↑(ang (scale n • x) a) * Complex.I) = _
  rw [ang_smul, Complex.ofReal_mul, mul_assoc, s]

theorem tilted_scaled (x : Ang) (n : ℕ) : tilted (scale n • x) = pert flow (drift x) n := by
  ext i j : 1
  simp only [tilted, pert, Matrix.of_apply, psi_scale, drift]

theorem scaled_trace_limit (x : Ang) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (Matrix.trace (tilted (scale n • x) ^ n)).re)
      atTop (𝓝 c) := by
  let _ : Nonempty Node := ⟨toral 0⟩
  obtain ⟨b, hb⟩ := solve_drift x
  obtain ⟨c, hc, ht⟩ := stochastic.positive_trace (drift x) b hb
  refine ⟨c, hc, ?_⟩
  simp only [tilted_scaled]
  exact (Complex.continuous_re.tendsto _).comp ht

end AQ.Walk
