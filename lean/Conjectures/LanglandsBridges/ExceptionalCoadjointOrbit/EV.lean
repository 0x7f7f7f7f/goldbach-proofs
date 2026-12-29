import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Chart
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Natural

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J k S : Type} [Field k] [CommRing S] [Algebra k S]
  (f : J → MvPolynomial I k) (D : I → MvPolynomial I k)

theorem evA_self (x : I → k) : evA f x = ev f x := by
  funext j
  exact congrFun (aeval_eq_eval x) (f j)

theorem evA_compP (x : I → S) : evA (compP f D) x = evA f (evA D x) := by
  have h : (aeval x).comp (aeval D) = aeval (evA D x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  funext j
  exact AlgHom.congr_fun h (f j)

theorem ev_compP (x : I → k) : ev (compP f D) x = ev f (ev D x) := by
  simpa only [evA_self] using evA_compP f D x

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)

theorem evA_pol (x : Fin n → S) : evA (pol a p k) x = phi a p x := by
  funext j
  rw [evA, pol, phi_map]
  simp only [← aeval_eq_eval₂Hom, aeval_X]

theorem ev_pol (x : Fin n → k) : ev (pol a p k) x = phi a p x := by
  rw [← evA_self, evA_pol]

theorem ev_chart (q : Fin n) (P : Fin n → Slot r n → k) (x : Fin n → k) (i : Fin n) :
    ev (chart a p q P) x i = if i = q then x q else ∑ j, P i j * phi a p x j := by
  rw [ev, chart, apply_ite (eval x), eval_X, map_sum]
  simp only [map_mul, eval_C, ← ev_pol a p x, ev]

theorem evA_mat (x : Fin n → S) :
    (mat a p k).map (eval₂Hom (algebraMap k S) x) = word a p x := by
  rw [mat, word_map]
  simp only [← aeval_eq_eval₂Hom, aeval_X]

theorem ev_mat (x : Fin n → k) : (mat a p k).map (eval x) = word a p x := by
  rw [mat, word_map]
  simp only [eval_X]

end ECO
