import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicScale
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicX

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

private theorem qpol_right (z : A) (x y : T → A) (i : H) :
    qpol x (fun j => z * y j) i = z * qpol x y i := by
  fin_cases i <;> simp [qpol] <;> ring

private theorem bilinear (z : A) (x y : T → A) :
    (∑ i, x i * (z * y i)) = z * ∑ i, x i * y i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem rescale_q (z : A) (m : L → A) (x y : T → A) :
    chartQ m x (fun i => z * y i) = z ^ 2 * chartQ m x y := by
  rw [chartQ, chartQ, mul_add (z ^ 2), Finset.mul_sum, ← pair_mul_right, ← pair_mul_right]
  congr 1
  · ring
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [← sq_mul_qf, mul_left_comm]

private theorem rescale_dx (z : A) (m : L → A) (x y a : T → A) :
    dx m x (fun i => z * y i) a = z * dx (fun r => z * m r) x y a := by
  have hl : lb (fun r => z * m r) = (fun i => z * lb m i) := rfl
  rw [dx, dx, hl, mul_add z (_ - _), Finset.mul_sum, bilinear, ← pair_mul_right,
    ← pair_mul_right, ← pair_mul_left]
  congr 1
  · ring
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [← sq_mul_qf, qpol_right]
    ring

private theorem rescale_dy (z : A) (m : L → A) (x y b : T → A) :
    dy m x (fun i => z * y i) b = dy (fun r => z * m r) x y b := by
  have hl : lb (fun r => z * m r) = (fun i => z * lb m i) := rfl
  rw [dy, dy, hl, ← pair_mul_right, ← pair_mul_right, ← pair_mul_left, ← pair_mul_left]
  congr 1
  · ring
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [← mul_qpol_left, qpol_right]
    ring

private theorem unscale {f c x y : A} (hc : f * c = 1) (h : f * x = y) :
    x = c * y := by
  rw [← h, ← mul_assoc, mul_comm c f, hc, one_mul]

private theorem unscale_sq {f c x y : A} (hc : f * c = 1) (h : f ^ 2 * x = y) :
    x = c ^ 2 * y :=
  unscale (by rw [← mul_pow, hc, one_pow]) h

theorem at_l (d : T → A) (c : A) (hc : F d * c = 1) (z : A) :
    chartL (xx d c) (fun i => z * rr d c i) = 0 := by
  have h := unscale_sq hc ((scale_l d c hc).trans (g_zero d))
  rw [chartL, bilinear, ← chartL, h, mul_zero, mul_zero]

theorem at_q (d : T → A) (c : A) (hc : F d * c = 1) (z : A) (m : L → A) :
    chartQ m (xx d c) (fun i => z * rr d c i) = -(z ^ 2 * c * m theta) := by
  rw [rescale_q, unscale hc (scale_q d c hc m)]
  ring

theorem at_dx (d : T → A) (c : A) (hc : F d * c = 1) (z : A) (m : L → A)
    (hf : Fits d (fun r => z * m r)) (a : T → A) :
    dx m (xx d c) (fun i => z * rr d c i) a = -(z * c * d 0 * a 16) := by
  rw [rescale_dx, unscale_sq hc ((scale_x d c hc _ a).trans (dx_zero d _ hf a))]
  linear_combination (-z * c * d 0 * a 16) * hc

theorem at_dy_of_zero (d : T → A) (c : A) (hc : F d * c = 1) (z : A) (m : L → A)
    (b : T → A) (hy : dyH d (fun r => z * m r) b = 0) :
    dy m (xx d c) (fun i => z * rr d c i) b = 0 := by
  rw [rescale_dy, unscale_sq hc ((scale_y d c hc _ b).trans hy), mul_zero]

end Conic
end EMF
