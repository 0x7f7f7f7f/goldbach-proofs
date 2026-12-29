import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EV
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Filtered
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Scaling
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Tri

noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]
  {q : Fin n} {P : Fin n → Slot r n → k}

theorem chart_fill (ha : Good p a) (hP : Project a p q P) :
    Fill (rwgt a q) (ev (chart a p q P)) := by
  intro x y i he
  by_cases hi : i = q
  · subst i
    simp only [ev_chart, ite_true, sub_self]
  rw [ev_chart, ev_chart, ite_eq_right hi, ite_eq_right hi, ← sub_eq_zero,
    sub_sub_sub_comm, sub_eq_zero, ← Finset.sum_sub_distrib]
  let d := fun l => if l = q then (0 : k) else x l - y l
  have hd := hP.2 d (by simp [d]) i hi
  rw [show x i - y i = d i by simp [d, hi], ← hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  by_cases hj : wt a i = ow a j
  · have he' (l : Fin n) (hl : wt a l < ow a j) : x l = y l := by
      apply he
      simp only [rwgt, ite_eq_right hi]
      split <;> omega
    rw [phi_diff ha x y j he']
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = q
    · subst l
      by_cases hq : wt a q = ow a j
      · have hxy : x q = y q := he q (by simp [rwgt, hi, hj, hq])
        simp [d, hxy]
      · rw [tangent_support ha k q j hq, zero_mul, zero_mul]
    · simp only [d, ite_eq_right hl]
  · rw [hP.1 i j hj, zero_mul, zero_mul]

theorem chart_inverse (ha : Good p a) (hP : Project a p q P) :
    ∃ D, Inv (chart a p q P) D :=
  fill_inverse (chart a p q P) (chart_fill ha hP)

theorem chart_scale (ha : Good p a) (hP : Project a p q P) (s : k) (x : Fin n → k) :
    ev (chart a p q P) (sc (wt a) s x) = sc (wt a) s (ev (chart a p q P) x) := by
  funext i
  change _ = s ^ wt a i * ev (chart a p q P) x i
  rw [ev_chart, ev_chart]
  by_cases hi : i = q
  · subst i
    simp only [ite_true, sc]
  rw [ite_eq_right hi, ite_eq_right hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : wt a i = ow a j
  · unfold sc
    rw [phi_scale ha x s j, hj, mul_left_comm]
  · rw [hP.1 i j hj, zero_mul, zero_mul, mul_zero]

theorem chart_inv_scale {D : Fin n → MvPolynomial (Fin n) k}
    (ha : Good p a) (hP : Project a p q P) (hD : Inv (chart a p q P) D)
    (s : k) (x : Fin n → k) :
    ev D (sc (wt a) s x) = sc (wt a) s (ev D x) := by
  have h := chart_scale ha hP s (ev D x)
  rw [(hD x).1] at h
  rw [← h, (hD _).2]

end ECO
