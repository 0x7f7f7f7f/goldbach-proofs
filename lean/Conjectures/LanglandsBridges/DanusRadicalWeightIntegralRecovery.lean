import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fin.Basic

theorem Conjectures.LanglandsBridges.DanusRadicalWeightIntegralRecovery : (by
  classical
  exact
    ∀ (K : Type) [Field K] (R : Subring K) (n : ℕ) (A : Fin n → K)
      (P : Fin n → MvPolynomial (Fin n) K) (x : Fin n → K),
      (∀ i, A i ∈ R ∧ (A i)⁻¹ ∈ R ∧ A i ≠ 0) →
      (∀ i d, (P i).coeff d ∈ R) →
      (∀ i j, j ∈ (P i).vars → j < i) →
      (∀ i, A i * x i + MvPolynomial.eval x (P i) ∈ R) →
      ∀ i, x i ∈ R) := by
  classical
  intro K _ R n A P x hA hP hv hx i
  apply Fin.strong_induction_on (motive := fun j : Fin n => x j ∈ R)
  intro j ih
  have he : MvPolynomial.eval x (P j) ∈ R := by
    rw [MvPolynomial.eval_eq]
    apply R.sum_mem
    intro d hd
    apply R.mul_mem (hP j d)
    apply R.prod_mem
    intro l hl
    exact R.pow_mem (ih l (hv j l (MvPolynomial.support_subset_vars_of_mem_support hd hl))) _
  have hm := R.sub_mem (hx j) he
  rw [add_sub_cancel_right] at hm
  have hres := R.mul_mem (hA j).2.1 hm
  rwa [← mul_assoc, inv_mul_cancel₀ (hA j).2.2, one_mul] at hres
