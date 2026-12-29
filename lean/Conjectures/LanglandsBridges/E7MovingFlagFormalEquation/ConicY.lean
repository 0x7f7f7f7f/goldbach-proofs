import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicQ

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

private def dualR (d : T → A) (w : H → A) : T → A :=
  ![-w 1 * d 4 + w 2 * d 2 + w 3 * d 1 + w 5 * d 0,
    w 1 * d 5 - w 2 * d 3 - w 4 * d 1 - w 6 * d 0,
    w 1 * d 7 - w 3 * d 3 + w 4 * d 2 + w 7 * d 0,
    w 2 * d 7 - w 3 * d 5 + w 4 * d 4 - w 8 * d 0,
    -w 1 * d 9 + w 5 * d 3 - w 6 * d 2 + w 7 * d 1,
    w 9 * d 0,
    -w 2 * d 9 + w 5 * d 5 - w 6 * d 4 - w 8 * d 1,
    w 9 * d 1,
    w 3 * d 9 - w 5 * d 7 - w 7 * d 4 - w 8 * d 2,
    w 4 * d 9 - w 6 * d 7 - w 7 * d 5 - w 8 * d 3,
    w 9 * d 2, w 9 * d 3, w 9 * d 4, w 9 * d 5, w 9 * d 7, w 9 * d 9, 0]

set_option maxHeartbeats 4000000 in
private theorem dualR_sum (d : T → A) (w : H → A) (b : T → A) :
    (∑ i : H, w i * qpol (R d) b i) = pair (dualR d w) b := by
  simp [pair, H, J, Fin.sum_univ_succ, qpol, R, dualR]
  ring

private def weights (d : T → A) (m : L → A) (i : H) : A :=
  F d * LD d m i + qpol (X d) (LT d m) i + m (e 6) * U d i

private theorem dy_split (d : T → A) (m : L → A) (h : Fits d m) (b : T → A) :
    dyH d m b =
      F d * pair (G (X d) (U d)) b +
      (X d 0 + m (e 6) * d 16) * pair (X d) b +
      F d * d 16 * pair (LT d m) b +
      pair (dualR d (weights d m)) b := by
  have hsum : (∑ i, G (X d) (U d) i * b i) =
      pair (G (X d) (U d)) b + X d 0 * b 16 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hd (i : H) : m (deep i) = LD d m i := congrFun h.2 i
  rw [dyH, hsum, pair_XR, pair_lb d m h, h.1, ← dualR_sum]
  simp only [hd, weights, show R d 16 = -d 16 from rfl]
  ring

set_option maxHeartbeats 30000000 in
private theorem dy_coeff (d : T → A) (m : L → A) (i : J) :
    F d * G (X d) (U d) i.castSucc +
    (X d 0 + m (e 6) * d 16) * X d i.castSucc +
    F d * d 16 * LT d m i.castSucc +
    dualR d (weights d m) i.castSucc = 0 := by
  fin_cases i <;> simp [dualR, weights, G, qpol, LD, LT, X, F, U] <;> ring

theorem dy_zero (d : T → A) (m : L → A) (h : Fits d m) (b : T → A) :
    dyH d m b = 0 := by
  rw [dy_split d m h b]
  simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← add_mul, dy_coeff,
    zero_mul]

end Conic
end EMF
