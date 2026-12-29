import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicDefs

noncomputable section
open scoped Classical

namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

set_option maxHeartbeats 8000000 in
theorem qf_X (d : T → A) (i : H) : qf (X d) i = F d * U d i := by
  fin_cases i <;> simp [qf, X, F, U] <;> ring

set_option maxHeartbeats 2000000 in
theorem qf_R (d : T → A) (i : H) : qf (R d) i = if i = 9 then -F d else 0 := by
  fin_cases i <;> simp [qf, R, F]
  ring

set_option maxHeartbeats 2000000 in
theorem pair_XR (d : T → A) : pair (X d) (R d) = -2 * d 16 * F d := by
  simp [pair, J, Fin.sum_univ_succ, X, R, F]
  ring

set_option maxHeartbeats 2000000 in
theorem qpol_X (d a : T → A) : qpol (X d) a 9 = d 16 * pair a (R d) := by
  simp [qpol, X, pair, J, Fin.sum_univ_succ, R]
  ring

set_option maxHeartbeats 2000000 in
theorem pair_lb (d : T → A) (m : L → A) (h : Fits d m) : pair (lb m) (R d) = -X d 0 := by
  rw [h.1]
  simp [pair, J, Fin.sum_univ_succ, LT, R, X]
  ring

private theorem qf_scale (x : T → A) (c : A) (i : H) :
    qf (fun j => c * x j) i = c ^ 2 * qf x i := by
  fin_cases i <;> simp [qf] <;> ring

private theorem rr_qf (d : T → A) (c : A) (hc : F d * c = 1) (i : H) :
    qf (rr d c) i = if i = 9 then -c else 0 := by
  rw [show qf (rr d c) i = _ from qf_scale (R d) c i, qf_R]
  split
  · linear_combination -c * hc
  · exact mul_zero _

private theorem pair_scaled (d : T → A) (c : A) (hc : F d * c = 1) :
    pair (xx d c) (rr d c) = -2 * c * d 16 := by
  calc
    _ = c ^ 2 * pair (X d) (R d) := by
      unfold pair
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [xx, rr]
      ring
    _ = _ := by
      rw [pair_XR]
      linear_combination (-2 * c * d 16) * hc

set_option maxHeartbeats 1000000 in
theorem scale_q (d : T → A) (c : A) (hc : F d * c = 1) (m : L → A) :
    F d * chartQ m (xx d c) (rr d c) = -m theta := by
  have hp : pair (lb m) (rr d c) = c * pair (lb m) (R d) := by
    unfold pair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rr, mul_left_comm]
  have hx : qf (xx d c) 9 = -c * d 16 ^ 2 := by
    rw [show qf (xx d c) 9 = _ from qf_scale (X d) c 9, qf_X]
    rw [show U d 9 = -(d 16 ^ 2) from rfl]
    linear_combination (-c * d 16 ^ 2) * hc
  have hb : qpol (xx d c) (lb m) 9 = c * (d 16 * pair (lb m) (R d)) := by
    rw [← qpol_X]
    simp [qpol, xx]
    ring
  unfold chartQ
  simp only [rr_qf d c hc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [pair_scaled d c hc, hp, hx, hb, show rr d c 16 = c * (-d 16) from rfl,
    show deep 9 = theta from rfl]
  linear_combination (-m theta) * hc

end Conic
end EMF
