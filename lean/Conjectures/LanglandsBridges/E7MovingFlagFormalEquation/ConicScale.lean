import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicQ

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

private theorem sq_mul_pair (f u v : A) : f ^ 2 * (u * v) = (f * u) * (f * v) := by
  ring

theorem pair_mul_left (f : A) (x y : T → A) :
    f * pair x y = pair (fun i => f * x i) y := by
  simp only [pair, Finset.mul_sum, mul_assoc]

theorem pair_mul_right (f : A) (x y : T → A) :
    f * pair x y = pair x (fun i => f * y i) := by
  rw [pair, pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

set_option maxHeartbeats 2000000 in
theorem sq_mul_qf (f : A) (x : T → A) (i : H) :
    f ^ 2 * qf x i = qf (fun j => f * x j) i := by
  fin_cases i <;> simp [qf] <;> ring

set_option maxHeartbeats 2000000 in
theorem mul_qpol_left (f : A) (x a : T → A) (i : H) :
    f * qpol x a i = qpol (fun j => f * x j) a i := by
  fin_cases i <;> simp [qpol] <;> ring

set_option maxHeartbeats 2000000 in
private theorem mul_G (f : A) (x : T → A) (u : H → A) (i : T) :
    f * G x u i = G (fun j => f * x j) (fun j => f * u j) i := by
  fin_cases i <;> simp [G] <;> ring

set_option maxHeartbeats 2000000 in
private theorem gl_as_G (x : T → A) (i : T) : gl x i = G x (qf x) i := by
  fin_cases i <;> simp [gl, G, qf] <;> ring

private theorem xx_cancel (d : T → A) (c : A) (hc : F d * c = 1) :
    (fun i => F d * xx d c i) = X d := by
  funext i
  rw [xx, ← mul_assoc, hc, one_mul]

private theorem rr_cancel (d : T → A) (c : A) (hc : F d * c = 1) :
    (fun i => F d * rr d c i) = R d := by
  funext i
  rw [rr, ← mul_assoc, hc, one_mul]

private theorem cancel_qpol_x (d : T → A) (c : A) (hc : F d * c = 1)
    (a : T → A) (i : H) :
    F d * qpol (xx d c) a i = qpol (X d) a i := by
  rw [mul_qpol_left, xx_cancel d c hc]

private theorem cancel_qpol_r (d : T → A) (c : A) (hc : F d * c = 1)
    (b : T → A) (i : H) :
    F d * qpol (rr d c) b i = qpol (R d) b i := by
  rw [mul_qpol_left, rr_cancel d c hc]

private theorem cancel_pair_r (d : T → A) (c : A) (hc : F d * c = 1) (a : T → A) :
    F d * pair a (rr d c) = pair a (R d) := by
  rw [pair_mul_right, rr_cancel d c hc]

private theorem cancel_pair_x (d : T → A) (c : A) (hc : F d * c = 1) (b : T → A) :
    F d * pair (xx d c) b = pair (X d) b := by
  rw [pair_mul_left, xx_cancel d c hc]

private theorem cancel_linear_r (d : T → A) (c : A) (hc : F d * c = 1) (m : L → A) :
    F d * (pair (lb m) (rr d c) + m (e 6) * rr d c 16) =
      pair (lb m) (R d) + m (e 6) * R d 16 := by
  rw [mul_add, cancel_pair_r d c hc, mul_left_comm (F d), congrFun (rr_cancel d c hc) 16]

private theorem factor_cancel {f c u v : A} (hc : f * c = 1) (h : f * u = f * v) : u = v := by
  have he := congrArg (fun t => c * t) h
  simpa only [← mul_assoc, mul_comm c f, hc, one_mul] using he

private theorem cancel_qf_x (d : T → A) (c : A) (hc : F d * c = 1) (i : H) :
    F d * qf (xx d c) i = U d i := by
  apply factor_cancel hc
  rw [← mul_assoc, ← pow_two, sq_mul_qf, xx_cancel d c hc, qf_X]

private theorem cancel_qf_r (d : T → A) (c : A) (hc : F d * c = 1) (i : H) :
    F d * qf (rr d c) i = if i = 9 then -1 else 0 := by
  apply factor_cancel hc
  rw [← mul_assoc, ← pow_two, sq_mul_qf, rr_cancel d c hc, qf_R]
  split <;> simp

private theorem cancel_gl (d : T → A) (c : A) (hc : F d * c = 1) (i : T) :
    F d * gl (xx d c) i = G (X d) (U d) i := by
  rw [gl_as_G, mul_G, xx_cancel d c hc, funext (cancel_qf_x d c hc)]

theorem scale_l (d : T → A) (c : A) (hc : F d * c = 1) :
    F d ^ 2 * chartL (xx d c) (rr d c) = ∑ i, G (X d) (U d) i * R d i := by
  rw [chartL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_mul_pair, cancel_gl d c hc, congrFun (rr_cancel d c hc) i]

private theorem cancel_dx_tail (d : T → A) (c : A) (hc : F d * c = 1)
    (m : L → A) (a : T → A) :
    F d ^ 2 * (∑ i : H, (qpol a (lb m) i + m (e 6) * qpol (xx d c) a i) * qf (rr d c) i) =
      -(F d * qpol a (lb m) 9) - m (e 6) * qpol (X d) a 9 := by
  rw [Finset.mul_sum, Finset.sum_eq_single (9 : H)]
  · rw [sq_mul_pair, cancel_qf_r d c hc, ite_eq_left rfl, mul_add,
      mul_left_comm (F d) (m (e 6)), cancel_qpol_x d c hc]
    ring
  · intro i _ hi
    rw [sq_mul_pair, cancel_qf_r d c hc, ite_eq_right hi, mul_zero]
  · simp

theorem scale_x (d : T → A) (c : A) (hc : F d * c = 1) (m : L → A) (a : T → A) :
    F d ^ 2 * dx m (xx d c) (rr d c) a = dxH d m a := by
  have hl : F d ^ 2 * (∑ i, G a (qpol (xx d c) a) i * rr d c i) =
      ∑ i, G (fun j => F d * a j) (qpol (X d) a) i * R d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_mul_pair, mul_G, funext (cancel_qpol_x d c hc a), congrFun (rr_cancel d c hc) i]
  rw [dx, dxH, mul_add (F d ^ 2), mul_sub (F d ^ 2), hl,
    cancel_dx_tail d c hc, sq_mul_pair, cancel_pair_r d c hc, cancel_linear_r d c hc]
  ring

private theorem cancel_dy_tail (d : T → A) (c : A) (hc : F d * c = 1)
    (m : L → A) (b : T → A) :
    F d ^ 2 * (∑ i : H, (m (deep i) + qpol (xx d c) (lb m) i + m (e 6) * qf (xx d c) i) *
      qpol (rr d c) b i) =
      ∑ i : H, (F d * m (deep i) + qpol (X d) (lb m) i + m (e 6) * U d i) * qpol (R d) b i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_mul_pair, mul_add, mul_add, mul_left_comm (F d) (m (e 6)),
    cancel_qpol_x d c hc, cancel_qf_x d c hc, cancel_qpol_r d c hc]

theorem scale_y (d : T → A) (c : A) (hc : F d * c = 1) (m : L → A) (b : T → A) :
    F d ^ 2 * dy m (xx d c) (rr d c) b = dyH d m b := by
  have hl : F d ^ 2 * chartL (xx d c) b = F d * (∑ i, G (X d) (U d) i * b i) := by
    rw [pow_two, mul_assoc, chartL]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, cancel_gl d c hc]
  have hxy : F d ^ 2 * (rr d c 16 - pair (xx d c) (rr d c)) =
      F d * R d 16 - pair (X d) (R d) := by
    rw [pow_two, mul_assoc, mul_sub, congrFun (rr_cancel d c hc) 16, cancel_pair_x d c hc,
      mul_sub, cancel_pair_r d c hc]
  rw [dy, dyH, mul_add (F d ^ 2), mul_add (F d ^ 2), mul_add (F d ^ 2), hl,
    cancel_dy_tail d c hc, sq_mul_pair, mul_sub, cancel_pair_x d c hc,
    cancel_linear_r d c hc, ← mul_assoc (F d ^ 2), hxy]

end Conic
end EMF
