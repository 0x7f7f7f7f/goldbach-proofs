import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Descent
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EV

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J L k T : Type} [Field k] [CommRing T] [Algebra k T]

private theorem kernel_subst (F : J → MvPolynomial I k) (G : L → MvPolynomial J k)
    (x : I → T) : evA (fun l => aeval F (G l)) x = evA G (evA F x) := by
  have h : (aeval x).comp (aeval F) = aeval (evA F x) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  funext l
  exact AlgHom.congr_fun h (G l)

private theorem kernel_power [DecidableEq I] (p : ℕ) (q : I) (F : I → MvPolynomial I k)
    (x : I → T) : evA (power p q F) x = power p q (evA F x) := by
  funext i
  by_cases hi : i = q <;> simp [evA, power, hi]

variable [Infinite k]

private theorem kernel_transfer {F : J → MvPolynomial I k} {G : L → MvPolynomial J k}
    {H : L → MvPolynomial I k} (h : ∀ x, ev G (ev F x) = ev H x) (x : I → T) :
    evA G (evA F x) = evA H x := by
  have hpol : (fun l => aeval F (G l)) = H := by
    funext l
    apply MvPolynomial.funext
    intro y
    have he := kernel_subst F G y
    simp only [evA_self, h] at he
    exact congrFun he l
  rw [← kernel_subst, hpol]

private theorem kernel_left_inv {F : J → MvPolynomial I k} {G : I → MvPolynomial J k}
    (h : ∀ x, ev G (ev F x) = x) (x : I → T) : evA G (evA F x) = x := by
  have he (y : I → k) : ev G (ev F y) = ev (fun i => (X i : MvPolynomial I k)) y := by
    rw [h]
    funext i
    exact (eval_X i).symm
  rw [kernel_transfer he]
  funext i
  exact eval₂Hom_X' _ _ i

theorem kernel_of_factor {r n p : ℕ} {a : Fin n → Vec r}
    {C D : Fin n → MvPolynomial (Fin n) k} {E : Slot r n → MvPolynomial (Fin n) k}
    {R : Fin n → MvPolynomial (Slot r n) k} {q : Fin n}
    (hD : Inv C D) (hR : ∀ x, ev R (ev E x) = x) (h0 : ev E 0 = 0)
    (hf : ∀ x, ev (pol a p k) x = ev E (power p q (ev C x))) :
    Kernel a p q k D := by
  intro T _ _ x
  have hCD (y : Fin n → T) : evA C (evA D y) = y :=
    kernel_left_inv (fun z => (hD z).1) y
  have hDC (y : Fin n → T) : evA D (evA C y) = y :=
    kernel_left_inv (fun z => (hD z).2) y
  have hRE : Function.LeftInverse (evA (S := T) R) (evA E) := kernel_left_inv hR
  have hzero : evA E (0 : Fin n → T) = 0 := by
    funext j
    have hj := congrFun h0 j
    rw [ev, eval_zero, Pi.zero_apply] at hj
    rw [evA, eval₂Hom_zero_apply, hj, map_zero, Pi.zero_apply]
  have hfac (y : Fin n → k) : ev E (ev (power p q C) y) = ev (pol a p k) y := by
    rw [← evA_self (power p q C), kernel_power, evA_self, hf]
  have hfacT : evA (pol a p k) x = evA E (power p q (evA C x)) := by
    rw [← kernel_transfer hfac, kernel_power]
  have hker : (∀ j, evA (pol a p k) x j = 0) ↔ power p q (evA C x) = 0 := by
    constructor
    · intro hz
      apply hRE.injective
      rw [← hfacT, hzero]
      exact funext hz
    · intro hz
      rw [hfacT, hz, hzero]
      exact fun _ => rfl
  rw [hker]
  constructor
  · intro hz
    have hnil : (evA C x q) ^ p = 0 := by
      simpa only [power, ite_true, Pi.zero_apply] using congrFun hz q
    have hline : line q (evA C x q) = evA C x := by
      funext i
      by_cases hi : i = q
      · subst i
        simp [line]
      · have hi0 : evA C x i = 0 := by
          simpa only [power, ite_eq_right hi, Pi.zero_apply] using congrFun hz i
        rw [line, ite_eq_right hi, hi0]
    refine ⟨evA C x q, ⟨hnil, by rw [hline, hDC]⟩, ?_⟩
    rintro z ⟨_, hx⟩
    rw [← hx, hCD]
    simp [line]
  · rintro ⟨z, ⟨hz, hx⟩, _⟩
    rw [← hx, hCD]
    funext i
    by_cases hi : i = q <;> simp [power, line, hi, hz]

end ECO
