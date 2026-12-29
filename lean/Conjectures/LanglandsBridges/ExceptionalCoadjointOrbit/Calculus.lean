import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Chart

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I k : Type}

namespace Calculus

variable [Field k]

theorem eval_subst (x : I → k) (F : I → MvPolynomial I k) (f : MvPolynomial I k) :
    eval x (aeval F f) = eval (ev F x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
    rfl

theorem eval_line (x v : I → k) (f : MvPolynomial I k) :
    Polynomial.eval 0 (aeval (fun i => Polynomial.C (x i) +
      Polynomial.X * Polynomial.C (v i)) f) = eval x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf => simp only [map_mul, Polynomial.eval_mul, hf, aeval_X, eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]

theorem dif_const (x v : I → k) (c : k) : dif x v (C c) = 0 := by
  simp [dif, Polynomial.algebraMap_eq]

theorem dif_var (x v : I → k) (i : I) : dif x v (X i) = v i := by
  simp [dif, Polynomial.derivative_mul]

theorem dif_add (x v : I → k) (f g : MvPolynomial I k) :
    dif x v (f + g) = dif x v f + dif x v g := by
  simp only [dif, map_add, Polynomial.eval_add]

theorem dif_mul (x v : I → k) (f g : MvPolynomial I k) :
    dif x v (f * g) = dif x v f * eval x g + eval x f * dif x v g := by
  simp only [dif, map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, eval_line]

theorem dif_sum {J : Type} (x v : I → k) (s : Finset J) (f : J → MvPolynomial I k) :
    dif x v (∑ i ∈ s, f i) = ∑ i ∈ s, dif x v (f i) := by
  simp only [dif, map_sum, Polynomial.eval_finsetSum]

theorem dif_subst [DecidableEq I] (F : I → MvPolynomial I k) (x v : I → k) (q : I)
    (hv : ∀ i, dif x v (F i) = if i = q then 1 else 0) (f : MvPolynomial I k) :
    eval (ev F x) (pderiv q f) = dif x v (aeval F f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [pderiv_C, map_zero, aeval_C, MvPolynomial.algebraMap_eq, dif_const]
  | add f g hf hg => rw [map_add, map_add, map_add, dif_add, hf, hg]
  | mul_X f i hf =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, dif_mul,
      aeval_X, eval_X, hv, eval_subst x F f]
    by_cases hi : i = q
    · subst i
      simp [ev]
    · simp [ev, hi, pderiv_X_of_ne hi]

end Calculus

theorem dif_inverse [DecidableEq I] [Field k] [Infinite k] {C D : I → MvPolynomial I k}
    (h : Inv C D) (x v : I → k) (q : I)
    (hv : ∀ i, dif x v (C i) = if i = q then 1 else 0) (f : MvPolynomial I k) :
    eval (ev C x) (pderiv q (aeval D f)) = dif x v f := by
  have hi : aeval C (aeval D f) = f := by
    apply MvPolynomial.funext
    intro y
    rw [Calculus.eval_subst, Calculus.eval_subst, (h y).2]
  rw [Calculus.dif_subst C x v q hv, hi]

theorem chart_dif [Field k] {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (q : Fin n)
    (P : Fin n → Slot r n → k) (x v : Fin n → k) (hq : v q = 1)
    (hp : ∀ j, dif x v (pol a p k j) = 0) (i : Fin n) :
    dif x v (chart a p q P i) = if i = q then 1 else 0 := by
  by_cases hi : i = q
  · simp [chart, hi, Calculus.dif_var, hq]
  · simp only [chart, hi, ↓reduceIte, Calculus.dif_sum, Calculus.dif_mul,
      Calculus.dif_const, hp, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]

end ECO
