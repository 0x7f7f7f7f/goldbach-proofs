import Conjectures.TriangleLogSaving.Za01.Basic
import Conjectures.TriangleLogSaving.Za01.Theta.Result
import Conjectures.TriangleLogSaving.Za01.Laplace.Result
import Conjectures.TriangleLogSaving.Za01.Mellin.Result
import Conjectures.TriangleLogSaving.Za01.Transform.Result

noncomputable section
open MeasureTheory
namespace ZetaWindow

theorem phi_cont : Continuous phi := (phi_smooth 0).continuous

theorem phi_env : env 0 phi := by
  simpa only [env, Nat.cast_zero, mul_zero, add_zero, iteratedDeriv_zero] using phi_decay 0

theorem phi_transform : trans phi = xi := by
  refine trans_phi theta_diff theta_second (trans_diff phi_cont phi_env) (fun s => ?_)
  simpa only [pow_zero, one_mul] using decay_integrable phi_cont phi_env s 0

/- Each real derivative contributes one factor of the negative centered parameter. -/
private lemma phi_deriv_transform (k : ℕ) (s : ℂ) :
    trans (iteratedDeriv k phi) s = (-(s-1/2))^k * xi s := by
  induction k with
  | zero => simp [phi_transform]
  | succ k ih =>
    have hd := ContDiff.differentiable_iteratedDeriv' k (phi_smooth (k+1))
    have hc := ContDiff.continuous_iteratedDeriv' (k+1) (phi_smooth (k+1))
    have hg := phi_decay (k+1)
    rw [iteratedDeriv_succ] at hc hg ⊢
    rw [trans_derivative hd hc (phi_decay k) hg s, ih, pow_succ', mul_assoc]

variable {m : ℕ}

theorem basis_cont (i : Fin (m+1)) : Continuous (basis m i) :=
  ContDiff.continuous_iteratedDeriv' _ (phi_smooth _)

theorem basis_sym (i : Fin (m+1)) : sym (basis m i) := by
  intro x
  have h := iteratedDeriv_comp_neg (2*i.val) phi x
  rw [show (fun y => phi (-y)) = phi from funext phi_sym, (even_two_mul _).neg_pow,
    one_pow, one_smul] at h
  exact h.symm

theorem basis_env (i : Fin (m+1)) : env m (basis m i) := by
  obtain ⟨C, hC, h⟩ := phi_decay (2*i.val)
  refine ⟨C, hC, fun x => (h x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  apply Real.exp_monotone
  refine sub_le_sub (mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)) le_rfl
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  push_cast
  linarith

theorem basis_transform (i : Fin (m+1)) (s : ℂ) :
    trans (basis m i) s = (s-1/2)^(2*i.val) * xi s := by
  rw [basis, phi_deriv_transform, (even_two_mul _).neg_pow]

def synthesis {m : ℕ} (c : Fin (m+1) → ℝ) (x : ℝ) :=
  ∑ i, c i * basis m i x

theorem synthesis_cont (c : Fin (m+1) → ℝ) : Continuous (synthesis c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (basis_cont i)

theorem synthesis_sym (c : Fin (m+1) → ℝ) : sym (synthesis c) := by
  intro x
  simp only [synthesis, basis_sym _ x]

theorem synthesis_env (c : Fin (m+1) → ℝ) : env m (synthesis c) := by
  have hb := fun i : Fin (m+1) => basis_env i
  unfold env decay at hb
  choose C hC h using hb
  have hn : 0 ≤ ∑ i, |c i| * C i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC i).le
  refine ⟨(∑ i, |c i| * C i) + 1, by positivity, fun x => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i x) (abs_nonneg _)

theorem synthesis_transform (c : Fin (m+1) → ℝ) (s : ℂ) :
    trans (synthesis c) s = (∑ i, (c i : ℂ) * (s-1/2)^(2*i.val)) * xi s := by
  let g (i : Fin (m+1)) (x : ℝ) :=
    (c i : ℂ) * (Complex.exp ((s-1/2)*x) * basis m i x)
  have hi (i : Fin (m+1)) : Integrable (g i) := by
    simpa only [g, pow_zero, one_mul] using
      (decay_integrable (basis_cont i) (basis_env i) s 0).const_mul (c i : ℂ)
  calc
    trans (synthesis c) s = ∫ x : ℝ, ∑ i, g i x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [synthesis, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, g]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ i, ∫ x : ℝ, g i x := integral_finsetSum _ (fun i _ => hi i)
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (∫ x : ℝ, g i x) = (c i : ℂ) * trans (basis m i) s from
        integral_const_mul _ _, basis_transform, mul_assoc]

theorem synthesis_data {m : ℕ} (c : Fin (m+1) → ℝ) :
    Continuous (synthesis c) ∧ sym (synthesis c) ∧ env m (synthesis c) ∧
      ∀ s : ℂ, trans (synthesis c) s = (∑ i, (c i : ℂ) * (s-1/2)^(2*i.val)) * xi s :=
  ⟨synthesis_cont c, synthesis_sym c, synthesis_env c, synthesis_transform c⟩

end ZetaWindow
