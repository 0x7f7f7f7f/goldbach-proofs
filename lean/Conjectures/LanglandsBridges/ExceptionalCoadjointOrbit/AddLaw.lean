import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.MatrixODE
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Descent
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EV

noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {k S I : Type} [Field k] [CommRing S] [Algebra k S] [DecidableEq I]

private theorem restrict_deriv (q : I) (f : MvPolynomial I k) :
    derivative (MvPolynomial.aeval (line q (X : Polynomial k)) f) =
      MvPolynomial.aeval (line q (X : Polynomial k)) (MvPolynomial.pderiv q f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply, derivative_C,
      MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg =>
    rw [map_add, derivative_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, derivative_mul, hf, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : i = q <;> simp [line, h]

private theorem restrict_eval (q : I) (f : MvPolynomial I k) (s : S) :
    aeval s (MvPolynomial.aeval (line q (X : Polynomial k)) f) =
      MvPolynomial.aeval (line q s) f := by
  have h : (aeval s).comp (MvPolynomial.aeval (line q (X : Polynomial k))) =
      MvPolynomial.aeval (line q s) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    by_cases hi : i = q <;> simp [line, hi]
  exact AlgHom.congr_fun h f

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (q : Fin n)
    (D : Fin n → MvPolynomial (Fin n) k)

-- Restrict the composed matrix to the coordinate line over the polynomial ring.
private def axisMat : Matrix (Slot r n) (Slot r n) (Polynomial k) :=
  Matrix.of fun i j => MvPolynomial.aeval (line q (X : Polynomial k))
    (MvPolynomial.aeval D (mat a p k i j))

private theorem axis_aeval (s : S) :
    (axisMat a p q D).map (aeval s) = word a p (evA D (line q s)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, axisMat, Matrix.of_apply, restrict_eval, MvPolynomial.aeval_eq_eval₂Hom]
  change evA (compP (fun l => mat a p k i l) D) (line q s) j = _
  rw [evA_compP, ← evA_mat (k := k)]
  rfl

private theorem axis_eval (s : k) :
    (axisMat a p q D).map (eval s) = word a p (ev D (line q s)) := by
  rw [← coe_aeval_eq_eval, axis_aeval, evA_self]

theorem add_of_ode {p : ℕ} [Infinite k] [CharP k p] {a : Fin n → Vec r} {q : Fin n}
    {D : Fin n → MvPolynomial (Fin n) k} {N : Matrix (Slot r n) (Slot r n) k}
    (hp : 0 < p) (hz : ev D 0 = 0) (ho : ODE a p q k D N) :
    ECO.Additive a p q k D := by
  have h0 : (axisMat a p q D).map (eval 0) = 1 := by
    have hline : line q (0 : k) = 0 := by
      funext i
      simp [line]
    rw [axis_eval, hline, hz, word_zero]
  have hd (i j : Slot r n) : derivative (axisMat a p q D i j) =
      ∑ l, C (N i l) * axisMat a p q D l j := by
    apply Polynomial.funext
    intro t
    change eval t (derivative (MvPolynomial.aeval (line q (X : Polynomial k))
      (MvPolynomial.aeval D (mat a p k i j)))) = _
    rw [restrict_deriv, ← coe_aeval_eq_eval, restrict_eval, MvPolynomial.aeval_eq_eval, ho,
      ← axis_eval a p q D t]
    simp only [Matrix.mul_apply, Matrix.map_apply, coe_aeval_eq_eval, eval_finsetSum,
      eval_mul, eval_C]
  intro T _ _ z t hzpow _
  rw [← axis_aeval, ← axis_aeval, ← axis_aeval]
  exact matrix_ode_add hp _ N h0 hd z t hzpow

end ECO
