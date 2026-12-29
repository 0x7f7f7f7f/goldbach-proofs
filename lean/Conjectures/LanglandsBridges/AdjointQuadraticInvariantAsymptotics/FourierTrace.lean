import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierBound
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierExpansion

/-!
A pointwise limit theorem for a finite matrix with purely imaginary
perturbations. We only use an approximate eigenvector, so no theorem
on analytic dependence of eigenvalues is needed.
-/
noncomputable section
open scoped Classical
open Filter Topology
namespace AQ.Walk

variable {J : Type} [Fintype J] [DecidableEq J]
variable {P : Matrix J J ℝ} {T : ℕ → Matrix J J ℂ}

set_option maxHeartbeats 1200000 in
theorem Mixing.vector_limit (h : Mixing P) (b : ∀ n, Dom P (T n))
    (v : ℕ → J → ℂ) (z : ℕ → ℂ)
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 1))
    {w : ℂ} (hz : Tendsto (fun n => z n ^ n) atTop (𝓝 w))
    (herr : ∀ i, Tendsto (fun n : ℕ => (n : ℂ) * ((T n).mulVec (v n) i - z n * v n i))
      atTop (𝓝 0)) (i : J) :
    Tendsto (fun n => ∑ j, (T n ^ n) i j) atTop (𝓝 w) := by
  let e (n : ℕ) (j : J) := (T n).mulVec (v n) j - z n * v n j
  have he : Tendsto (fun n : ℕ => ∑ j, (n : ℝ) * ‖e n j‖) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (a := fun _ => ‖(0 : ℂ)‖) Finset.univ
      fun j _ => (herr j).norm
    simpa only [norm_mul, Complex.norm_natCast, norm_zero, Finset.sum_const_zero, e] using ht
  have ht : Tendsto (fun n => (T n ^ n).mulVec (v n) i - z n ^ n * v n i)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl := he.mul (hz.norm.const_add 1)
    rw [zero_mul] at hl
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards with n
    have hpow (m : ℕ) (hm : m ≤ n) : ‖z n ^ m‖ ≤ 1 + ‖z n ^ n‖ := by
      rw [norm_pow, norm_pow]
      rcases le_total ‖z n‖ 1 with ht | ht
      · exact (pow_le_one₀ (norm_nonneg _) ht).trans
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
      · exact (pow_le_pow_right₀ ht hm).trans (le_add_of_nonneg_left zero_le_one)
    have hv' (j : J) : ‖e n j‖ ≤ ∑ k, ‖e n k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (e n k)) (Finset.mem_univ j)
    refine (h.iter_err (b n) (v n) (z n) n hpow hv' i).trans_eq ?_
    rw [← Finset.mul_sum, mul_right_comm]
  have ht' : Tendsto (fun n => (T n ^ n).mulVec (v n) i) atTop (𝓝 w) := by
    simpa only [sub_add_cancel, mul_one, zero_add] using ht.add (hz.mul (hv i))
  have hu (j : J) :
      Tendsto (fun n => (T n ^ n) i j * v n j - (T n ^ n) i j) atTop (𝓝 0) := by
    have hx := ((hv j).sub_const 1).norm
    rw [sub_self, norm_zero] at hx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hx
    filter_upwards with n
    rw [← mul_sub_one, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.control (b n) _ _ _)
  have hs := tendsto_finsetSum (a := fun _ => (0 : ℂ)) Finset.univ fun j _ => hu j
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_sub_cancel,
    Finset.sum_const_zero, sub_zero] using ht'.sub hs

def pert (P : Matrix J J ℝ) (y : J → ℝ) (n : ℕ) : Matrix J J ℂ :=
  Matrix.of fun i j => (P i j : ℂ) * Complex.exp (s n * (↑(y j) * Complex.I))

def testvec (b g : J → ℝ) (n : ℕ) (i : J) : ℂ :=
  pol 1 (↑(b i) * Complex.I) (g i) n

def testval (c : ℝ) (n : ℕ) : ℂ := Complex.exp (s n ^ 2 * c)

theorem testval_limit (c : ℝ) :
    Tendsto (fun n => testval c n ^ n) atTop (𝓝 (↑(Real.exp c) : ℂ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [testval, ← Complex.exp_nat_mul, ← mul_assoc, s_sq hn, one_mul, Complex.ofReal_exp]

theorem Mixing.pert_dom (h : Mixing P) (y : J → ℝ) (n : ℕ) :
    Dom P (pert P y n) := by
  intro i j
  rw [pert, Matrix.of_apply, norm_mul, s, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (h.nn i j)]

omit [Fintype J] [DecidableEq J] in
theorem pert_lim (P : Matrix J J ℝ) (y : J → ℝ) (i j : J) :
    Tendsto (fun n => pert P y n i j) atTop (𝓝 (P i j : ℂ)) := by
  simpa only [pert, Matrix.of_apply, mul_one] using
    ((jet_exp ((y j : ℂ) * Complex.I)).coeff (P i j)).lim

private theorem exp_column (a b c r : ℝ) :
    Jet (fun n => (r : ℂ) * Complex.exp (s n * (↑a * Complex.I)) *
      pol 1 (↑b * Complex.I) c n) (↑r) (↑(r * (a + b)) * Complex.I)
      (Complex.ofReal (r * (c - (a * b + a^2/2)))) := by
  have h := ((jet_exp (↑a * Complex.I)).coeff r).mul (jet_pol 1 (↑b * Complex.I) c)
  convert h using 1
  · ring
  · push_cast; ring
  · push_cast
    rw [mul_pow, Complex.I_sq]
    linear_combination -(↑r * ↑a * ↑b : ℂ) * Complex.I_sq

theorem Mixing.jet_apply (h : Mixing P) (y b g : J → ℝ) (i : J) :
    Jet (fun n => (pert P y n).mulVec (testvec b g n) i) 1
      (↑(P.mulVec (y+b) i) * Complex.I)
      (↑(P.mulVec (fun j => g j - (y j*b j + y j^2/2)) i)) := by
  have ht := jet_sum Finset.univ (fun j _ => exp_column (y j) (b j) (g j) (P i j))
  simp only [← Complex.ofReal_sum, ← Finset.sum_mul, h.row, Complex.ofReal_one] at ht
  exact ht

omit [Fintype J] [DecidableEq J] in
theorem testval_jet (b g : J → ℝ) (c : ℝ) (i : J) :
    Jet (fun n => testval c n * testvec b g n i) 1 (↑(b i) * Complex.I) (↑(g i + c)) := by
  simpa only [testval, testvec, Complex.ofReal_add, one_mul, zero_mul, mul_one, add_zero]
    using (jet_exp_sq c).mul (jet_pol 1 (↑(b i) * Complex.I) (g i))

theorem Mixing.poisson_two [Nonempty J] (h : Mixing P) (y b : J → ℝ) :
    ∃ (g : J → ℝ) (c : ℝ), ∀ i,
      P.mulVec (fun j => g j - (y j * b j + y j ^ 2 / 2)) i = g i + c := by
  let v (j : J) := y j * b j + y j ^ 2 / 2
  obtain ⟨g, c, hg⟩ := h.poisson (-(P.mulVec v))
  refine ⟨g, c, fun i => ?_⟩
  change P.mulVec (g - v) i = _
  rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_add_neg]
  exact hg i

theorem Mixing.pert_err (h : Mixing P) (y b g : J → ℝ) (c : ℝ)
    (hb : P.mulVec (y + b) = b)
    (he : ∀ i, P.mulVec (fun j => g j - (y j * b j + y j ^ 2 / 2)) i = g i + c)
    (i : J) :
    Tendsto (fun n : ℕ => (n : ℂ) * ((pert P y n).mulVec (testvec b g n) i -
        testval c n * testvec b g n i)) atTop (𝓝 0) := by
  have hj := h.jet_apply y b g i
  rw [hb, he] at hj
  exact Jet.sub_err (f := fun n => (pert P y n).mulVec (testvec b g n) i)
    (g := fun n => testval c n * testvec b g n i)
    (a := 1) (b := ↑(b i) * Complex.I) (c := ↑(g i + c)) hj (testval_jet b g c i)

theorem Mixing.positive_trace [Nonempty J] (h : Mixing P) (y b : J → ℝ)
    (hb : P.mulVec (y + b) = b) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => Matrix.trace (pert P y n ^ n)) atTop (𝓝 (c : ℂ)) := by
  obtain ⟨g, c, he⟩ := h.poisson_two y b
  have hvec (i : J) : Tendsto (fun n => testvec b g n i) atTop (𝓝 1) := by
    have hx := (jet_pol 1 (Complex.ofReal (b i) * Complex.I) (Complex.ofReal (g i))).lim
    exact hx.congr' (f₂ := fun n => testvec b g n i) (Eventually.of_forall fun n => rfl)
  let a := Classical.arbitrary J
  have hu := h.vector_limit (T := pert P y) (h.pert_dom y) (testvec b g) (testval c)
    hvec (testval_limit c) (h.pert_err y b g c hb he) a
  exact ⟨Real.exp c, Real.exp_pos _, h.trace_of_row (T := pert P y) (h.pert_dom y)
    (pert_lim P y) a hu⟩

end AQ.Walk
