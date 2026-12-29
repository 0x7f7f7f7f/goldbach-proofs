import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Parameters
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Exchange

noncomputable section
namespace Flag8.Lab
open EIC Matrix
variable {K : Type} [Field K] (l : Lab) [CharP K 3]

theorem exchange21 (t : K) :
    l.X u2 t * l.X u1 t = l.X u1 t * l.X u5 (t^2) * l.X u2 t := by
  have h := l.exchange (show Rt u2 by decide +kernel) (show Rt u1 by decide +kernel)
    (by decide +kernel) (e 3) (by decide +kernel) (by decide +kernel) t t
  rw [show u2+u1 = u5 by decide +kernel,show sign K u2 u1 = 1 by
    unfold sign; exact ite_eq_left (by decide +kernel),mul_one,← pow_two] at h
  exact h

theorem exchange04 (t : K) :
    l.X u0 (-t) * l.X u4 (-t) = l.X u4 (-t) * l.X u6 (-(t^2)) * l.X u0 (-t) := by
  have h := l.exchange (show Rt u0 by decide +kernel) (show Rt u4 by decide +kernel)
    (by decide +kernel) (-e 4) (by decide +kernel) (by decide +kernel) (-t) (-t)
  rw [show u0+u4 = u6 by decide +kernel,show sign K u0 u4 = -1 by
    unfold sign; exact ite_eq_right (by decide +kernel),show -t * (-t * -1) = -(t^2) by ring] at h
  exact h

omit [CharP K 3] in
theorem relay {A B C D R S : Mat K}
    (h1 : S*A = A*S) (h2 : R*A = A*C*R) (h3 : S*B = B*D*S)
    (h4 : R*B = B*R) (h5 : C*B = B*C) (h6 : R*D = D*R) :
    R*S*(A*B) = A*B*C*D*(R*S) := by
  rw [← mul_assoc,Matrix.mul_assoc R S,h1,← Matrix.mul_assoc R A,h2,
      Matrix.mul_assoc _ S B,h3,← mul_assoc,← mul_assoc,← mul_assoc,
      Matrix.mul_assoc _ R B,h4,← mul_assoc,Matrix.mul_assoc A C B,h5,
      ← mul_assoc,Matrix.mul_assoc _ R D,h6]
  simp only [mul_assoc]

theorem first_case (t : K) :
    l.shape t =
      l.X u2 t * l.X u0 (-t) * (l.X u1 t * l.X u4 (-t)) *
        (l.X u0 t * l.X u2 (-t) * l.X u3 t * l.X u2 (-t) * l.X u0 t) := by
  have h := relay
    (l.X_commute (show Rt u0 by decide +kernel) (show Rt u1 by decide +kernel)
      (by decide +kernel) (by decide +kernel) (-t) t)
    (l.exchange21 t) (l.exchange04 t)
    (l.X_commute (show Rt u2 by decide +kernel) (show Rt u4 by decide +kernel)
      (by decide +kernel) (by decide +kernel) t (-t))
    (l.X_commute (show Rt u5 by decide +kernel) (show Rt u4 by decide +kernel)
      (by decide +kernel) (by decide +kernel) (t^2) (-t))
    (l.X_commute (show Rt u2 by decide +kernel) (show Rt u6 by decide +kernel)
      (by decide +kernel) (by decide +kernel) t (-(t^2)))
  have h' : l.X u2 t * l.X u0 (-t) * (l.X u0 t * l.X u2 (-t)) = 1 := by
    rw [← mul_assoc,Matrix.mul_assoc _ (l.X u0 (-t)),l.X_add (show Rt u0 by decide +kernel),
        neg_add_cancel,l.X_zero,mul_one,l.X_add (show Rt u2 by decide +kernel),add_neg_cancel,l.X_zero]
  rw [h]
  unfold shape norm
  simp only [← mul_assoc]
  rw [Matrix.mul_assoc _ (l.X u0 t) (l.X u2 (-t)),
    Matrix.mul_assoc _ (l.X u0 (-t)) (l.X u0 t * _),
    Matrix.mul_assoc _ (l.X u2 t),← Matrix.mul_assoc (l.X u2 t),h',mul_one]

end Flag8.Lab
