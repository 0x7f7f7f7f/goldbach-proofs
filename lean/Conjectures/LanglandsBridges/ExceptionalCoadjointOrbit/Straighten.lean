import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Criteria
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Calculus
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Direction
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ChartInv
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Factor
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Project

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {q : Fin n}
  {k : Type} [Field k] {P : Fin n → Slot r n → k}
  {D : Fin n → MvPolynomial (Fin n) k} {b : Fin n → k}

theorem straight_deriv [Infinite k] (ha : Good p a) (hr : Regular a p k)
    (hc : Raise a p (Polynomial k)) (hb : Joint a p q b)
    (hD : Inv (chart a p q P) D) :
    ODE a p q k D (combo a p b) ∧
    ∀ (x : Fin n → k) j, eval x (pderiv q (compP (pol a p k) D j)) = 0 := by
  have deriv (x : Fin n → k) :
      ∃ v, (mat a p k).map (dif (ev D x) v) = combo a p b * word a p (ev D x) ∧
      (∀ j, dif (ev D x) v (pol a p k j) = 0) ∧
      (∀ f, eval x (pderiv q (aeval D f)) = dif (ev D x) v f) := by
    obtain ⟨v, hv, hM, hf⟩ := get_direction ha hr hc hb (ev D x)
    refine ⟨v,hM,hf,?_⟩
    intro f
    have he := dif_inverse hD (ev D x) v q (chart_dif a p q P _ _ hv hf) f
    rwa [(hD x).1] at he
  constructor
  · intro x l j
    obtain ⟨v,hM,_,he⟩ := deriv x
    rw [he, ← hM]
    rfl
  · intro x j
    obtain ⟨v,_,hf,he⟩ := deriv x
    rw [compP, he, hf]

theorem straight_zero (hD : Inv (chart a p q P) D) : ev D 0 = 0 := by
  have h : ev (chart a p q P) 0 = 0 := by
    funext i
    simp [ev_chart, phi_zero]
  simpa only [h] using (hD 0).2

theorem straight_scale (ha : Good p a) (hP : Project a p q P)
    (hD : Inv (chart a p q P) D) (s : k) (x : Fin n → k) :
    ev (compP (pol a p k) D) (sc (wt a) s x) =
      sc (ow a) s (ev (compP (pol a p k) D) x) := by
  rw [ev_compP, ev_compP, ev_pol, ev_pol, chart_inv_scale ha hP hD]
  exact funext (phi_scale ha _ s)

theorem straight_rec (hD : Inv (chart a p q P) D) (x : Fin n → k)
    (i : Fin n) (hi : i ≠ q) :
    ∑ j, P i j * ev (compP (pol a p k) D) x j = x i := by
  have h := congrFun (hD x).1 i
  rw [ev_chart, ite_eq_right hi] at h
  simpa only [ev_compP, ev_pol] using h

theorem straight_top (hw : ∀ i, wt a i < p * (p+1)) (htop : TopOK a p k)
    (hP : Project a p q P) (hD : Inv (chart a p q P) D)
    (hd : Descent a p q (compP (pol a p k) D)) :
    ∃ j, Exc a p q (compP (pol a p k) D) j ≠ 0 := by
  obtain ⟨x,hl,j,hne⟩ := htop
  let y := ev (chart a p q P) x
  have hz : zap q y = 0 := by
    funext i
    by_cases he : i = q
    · simp [zap,he]
    rw [zap, ite_eq_right he]
    change ev (chart a p q P) x i = 0
    rw [ev_chart, ite_eq_right he]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hw' : wt a i = ow a l
    · rw [hl l (hw' ▸ hw i),mul_zero]
    · rw [hP.1 i l hw',zero_mul]
  refine ⟨j, ?_⟩
  intro hj
  have hy : ev D y = x := (hD x).2
  have h := hd y j
  rw [hj,hz,zero_mul,add_zero,ev_compP,ev_compP,hy,straight_zero hD,ev_pol,
    ev_pol,phi_zero] at h
  exact hne h

end ECO
