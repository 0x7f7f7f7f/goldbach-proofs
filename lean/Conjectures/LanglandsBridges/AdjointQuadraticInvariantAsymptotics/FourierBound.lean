import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierMarkov

noncomputable section
open scoped Classical
open Filter Topology
namespace AQ.Walk

variable {J : Type} [Fintype J] [DecidableEq J]
variable {P : Matrix J J ℝ} {Q : Matrix J J ℂ}

def Dom (P : Matrix J J ℝ) (Q : Matrix J J ℂ) : Prop :=
  ∀ i j, ‖Q i j‖ ≤ P i j

theorem Dom.power (b : Dom P Q) (n : ℕ) : Dom (P ^ n) (Q ^ n) := by
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (ih _ _) (b _ _) (norm_nonneg _) ((norm_nonneg _).trans (ih _ _))

theorem Mixing.control (h : Mixing P) (b : Dom P Q) (n : ℕ) (i j : J) :
    ‖(Q ^ n) i j‖ ≤ 1 := (b.power n _ _).trans (h.entry n i j)

theorem Mixing.sum_bound (h : Mixing P) (b : Dom P Q) (n : ℕ) (i : J) :
    ∑ j, ‖(Q ^ n) i j‖ ≤ 1 :=
  (Finset.sum_le_sum (s := Finset.univ) fun j _ => b.power n i j).trans_eq (h.rows n i)

theorem Mixing.apply_bound (h : Mixing P) (b : Dom P Q)
    {v : J → ℂ} {r : ℝ} (hv : ∀ i, ‖v i‖ ≤ r) (n : ℕ) (i : J) :
    ‖(Q ^ n).mulVec v i‖ ≤ r := by
  calc
    _ ≤ ∑ j, (P ^ n) i j * r := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (b.power n _ _) (hv _) (norm_nonneg _) (h.nn_pow _ _ _)
    _ = r := by rw [← Finset.sum_mul, h.rows, one_mul]

theorem Mixing.iter_err (h : Mixing P) (b : Dom P Q)
    (v : J → ℂ) (z : ℂ) (n : ℕ) {C ε : ℝ}
    (hz : ∀ m ≤ n, ‖z ^ m‖ ≤ C)
    (hv : ∀ i, ‖Q.mulVec v i - z * v i‖ ≤ ε) (i : J) :
    ‖(Q ^ n).mulVec v i - z ^ n * v i‖ ≤ (n : ℝ) * C * ε := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    let w : J → ℂ := (Q ^ n).mulVec v - z ^ n • v
    have hw (j : J) : ‖w j‖ ≤ (n : ℝ) * C * ε :=
      ih (fun m hm => hz m (Nat.le_succ_of_le hm)) j
    have hx : (Q ^ (n+1)).mulVec v i - z ^ (n+1) * v i =
        (Q ^ 1).mulVec w i + z ^ n * (Q.mulVec v i - z * v i) := by
      rw [pow_succ', pow_succ, ← Matrix.mulVec_mulVec]
      simp only [w, pow_one, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hn := hz n (Nat.le_succ n)
    have hh := mul_le_mul hn (hv i) (norm_nonneg _) ((norm_nonneg _).trans hn)
    refine (add_le_add (h.apply_bound b hw 1 i) hh).trans_eq ?_
    push_cast
    ring

variable {T : ℕ → Matrix J J ℂ}

theorem pow_limit (hp : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (P i j : ℂ)))
    (m : ℕ) (i j : J) :
    Tendsto (fun n => (T n ^ m) i j) atTop (𝓝 ((P ^ m) i j : ℂ)) := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ m ih =>
    simp only [pow_succ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact tendsto_finsetSum _ fun k _ => (ih k).mul (hp k j)

theorem Mixing.row_diff [Nonempty J] (h : Mixing P) (b : ∀ n, Dom P (T n))
    (hp : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (P i j : ℂ)))
    (i j k : J) : Tendsto (fun n => (T n ^ n) i k - (T n ^ n) j k) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have hc : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨m, hm⟩ := h.small (div_pos he hc)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ a : J,
      ‖(T n ^ m) i a - (T n ^ m) j a‖ < ε / (Fintype.card J : ℝ) := by
    refine eventually_all.mpr fun a => ?_
    have hlt : ‖((P ^ m) i a : ℂ) - (P ^ m) j a‖ < ε / (Fintype.card J : ℝ) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hm i j a
    exact ((pow_limit hp m i a).sub (pow_limit hp m j a)).norm.eventually (gt_mem_nhds hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  refine ⟨max m N, fun n hn => ?_⟩
  have hmn : m ≤ n := (le_max_left _ _).trans hn
  rw [dist_eq_norm, sub_zero, show T n ^ n = T n ^ m * T n ^ (n-m) by rw [← pow_add, Nat.add_sub_of_le hmn],
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ < ∑ _a : J, ε / (Fintype.card J : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h.control (b n) _ _ _)).trans_lt
        (hN n ((le_max_right _ _).trans hn) a)
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

theorem Mixing.trace_of_row [Nonempty J] (h : Mixing P) (b : ∀ n, Dom P (T n))
    (hp : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (P i j : ℂ)))
    (i : J) {z : ℂ} (hz : Tendsto (fun n => ∑ j, (T n ^ n) i j) atTop (𝓝 z)) :
    Tendsto (fun n => Matrix.trace (T n ^ n)) atTop (𝓝 z) := by
  have hd := tendsto_finsetSum (a := fun _ => (0 : ℂ)) Finset.univ
    (fun j _ => h.row_diff b hp j i j)
  simpa only [Finset.sum_sub_distrib, sub_add_cancel, Finset.sum_const_zero, zero_add,
    Matrix.trace, Matrix.diag_apply] using hd.add hz

end AQ.Walk
