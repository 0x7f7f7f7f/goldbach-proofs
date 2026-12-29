import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart

noncomputable section
open scoped Classical
namespace EMF.Word
variable {A : Type} [CommRing A]

set_option maxHeartbeats 2000000 in
private def polar (x : T → A) (r : H) : (T → A) →ₗ[A] A where
  toFun b := qpol x b r
  map_add' b c := by fin_cases r <;> simp [qpol] <;> ring
  map_smul' k b := by fin_cases r <;> simp [qpol] <;> ring

omit [CommRing A] in
theorem at_tan (l : L → A) (i : J) : lb l i.castSucc = l (tangent i) := by
  simp [lb, rootY]

set_option maxHeartbeats 1000000 in
private theorem last_zero (x : T → A) (r : H) :
    qpol x (Pi.single (Fin.last 16) 1) r = 0 := by
  fin_cases r <;> norm_num [qpol, Pi.single_apply]

private theorem sum_pol (x : T → A) (r : H) (l : L → A) :
    (∑ i : J, l (tangent i) * qpol x (Pi.single i.castSucc 1) r) = qpol x (lb l) r := by
  have he : (∑ i : T, lb l i • (Pi.single i (1 : A) : T → A)) = lb l := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have h := congrArg (polar x r) he
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  change (∑ i : T, lb l i * qpol x (Pi.single i 1) r) = qpol x (lb l) r at h
  simpa only [Fin.sum_univ_castSucc, last_zero, mul_zero, add_zero, at_tan] using h

theorem ledger_quad (x y : T → A) (l : L → A) :
    l (e 6) * ((y 16 - pair x y) * y 16 + ∑ i : H, qf x i * qf y i) +
    (∑ i : J, l (tangent i) * ((y 16 - pair x y) * y i.castSucc +
        ∑ r : H, qpol x (Pi.single i.castSucc 1) r * qf y r)) +
    (∑ i : H, l (deep i) * qf y i) = chartQ l x y := by
  have h₁ : (∑ i : J, l (tangent i) * ((y 16 - pair x y) * y i.castSucc)) =
      (y 16 - pair x y) * pair (lb l) y := by
    conv_rhs => rhs; unfold pair
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [at_tan, mul_left_comm]
  have h₂ : (∑ i : J, l (tangent i) * ∑ r : H, qpol x (Pi.single i.castSucc 1) r * qf y r) =
      ∑ r : H, qpol x (lb l) r * qf y r := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul, sum_pol]
  simp only [mul_add, Finset.sum_add_distrib, h₁, h₂]
  rw [chartQ]
  simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc]
  ring

end EMF.Word
