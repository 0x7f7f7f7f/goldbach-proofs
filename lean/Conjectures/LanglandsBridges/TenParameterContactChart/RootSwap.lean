import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Operators
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Ad
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Skew
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Jacobi

noncomputable section
open scoped Classical
/- The operator computations in this file are adapted from blhqqqqq's
   E8IntegralCartanObstruction.Conjugate and GroupComm (Goldbach Proofs,
   Apache-2.0). We work over a commutative ring containing a half and
   retain the signed parameter of the extra factor. -/
open EIC
namespace TC.Change

variable {K : Type} [CommRing K] {half : K} {a : L}

private theorem expand_intertwine (z : K) (d q b c f : Op K)
    (h₁ : d * b = b * d + c)
    (h₂ : q * b = b * q + c * d + f)
    (h₃ : c * q + f * d = 0)
    (h₄ : f * q = 0) :
    (1 + z • d + z ^ 2 • q) * b = (b + z • c + z ^ 2 • f) * (1 + z • d + z ^ 2 • q) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm]
  simp only [smul_mul_assoc, mul_smul_comm, h₁, h₂, h₄, smul_zero, add_zero,
    eq_neg_of_add_eq_zero_left h₃, smul_neg, smul_add]
  rw [mul_comm (z ^ 2) z, ← sq z]
  abel

private theorem quadratic_coeff (h2 : half * 2 = 1) (d q b c f : Op K) (hs : d * d = (2 : K) • q)
    (hc : c = d * b - b * d) (hf : (2 : K) • f = d * c - c * d) :
    q * b = b * q + c * d + f := by
  suffices he : (2 : K) • (q * b) = (2 : K) • (b * q + c * d + f) by
    simpa only [smul_smul, h2, one_smul] using congrArg (fun y : Op K => half • y) he
  rw [smul_add, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hs, hf,
    two_smul K (c * d), hc]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem cubic_coeff (ha : Rt a) (v : Space K) :
    ad (rootOp K a v) * quad K a + ad (quad K a v) * rootOp K a = 0 := by
  have hs (w : Space K) :
      rootOp K a (rootOp K a w) = (2 : K) • (coord w (-a) • rv K a) := by
    rw [← mul_apply_eq_comp, rootOp_sq K ha]
    rfl
  apply LinearMap.ext
  intro w
  change ad (rootOp K a v) (coord w (-a) • rv K a) +
    ad (coord v (-a) • rv K a) (rootOp K a w) = 0
  rw [map_smul, ad_rv_right _ ha, ad_smul, ad_rv K ha, LinearMap.smul_apply, hs, hs]
  rw [smul_neg, smul_comm (coord w (-a)) (2 : K), smul_comm (coord v (-a)) (2 : K),
    smul_comm (coord w (-a)) (coord v (-a)), neg_add_cancel]

private theorem x_ad_half (h2 : half * 2 = 1) (ha : Rt a) (z : K) (v : Space K) :
    x a z * ad v = ad (x a z v) * x a z := by
  have hd (w : Space K) : ad (rootOp K a w) = rootOp K a * ad w - ad w * rootOp K a := by
    simpa only [ad_rv K ha] using ad_bracket_ring (rv K a) w
  have hq := hd (rootOp K a v)
  rw [← mul_apply_eq_comp, rootOp_sq K ha, LinearMap.smul_apply, ad_smul] at hq
  have h₁ : rootOp K a * ad v = ad v * rootOp K a + ad (rootOp K a v) := by
    rw [hd v]
    abel
  have h₄ : ad (quad K a v) * quad K a = 0 := by
    change ad (coord v (-a) • rv K a) * quad K a = 0
    rw [ad_smul, ad_rv K ha, smul_mul_assoc, rootOp_quad K ha, smul_zero]
  have hx : x a z v = v + z • rootOp K a v + z ^ 2 • quad K a v := rfl
  rw [hx, ad_add, ad_add, ad_smul, ad_smul]
  exact expand_intertwine z _ _ _ _ _ h₁
    (quadratic_coeff h2 _ _ _ _ _ (rootOp_sq K ha) (hd v) hq)
    (cubic_coeff ha v) h₄

variable {b : L}

private theorem half_two_smul (h2 : half * 2 = 1) (y : Op K) :
    half • ((2 : K) • y) = y := by
  rw [smul_smul, h2, one_smul]

private def exp2 (half : K) (A : Op K) : Op K := 1 + A + half • (A * A)

private theorem exp2_root (h2 : half * 2 = 1) (ha : Rt a) (z : K) :
    exp2 half (z • rootOp K a) = x a z := by
  rw [exp2, x, smul_mul_smul_comm, rootOp_sq K ha, ← sq,
    smul_comm (z ^ 2) (2 : K), half_two_smul h2]

private theorem exp2_intertwine {g A B : Op K} (h : g * A = B * g) :
    g * exp2 half A = exp2 half B * g := by
  have hs : g * (A * A) = B * B * g := by
    rw [← mul_assoc, h, mul_assoc, h, ← mul_assoc]
  simp only [exp2, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hs, h]

private theorem root_intertwine (h2 : half * 2 = 1) (ha : Rt a) {g : Op K} {v : Space K}
    (h : g * ad (rv K a) = ad v * g) (z : K) :
    g * x a z = exp2 half (z • ad v) * g := by
  rw [← exp2_root h2 ha, ← ad_rv K ha]
  apply exp2_intertwine
  rw [mul_smul_comm, smul_mul_assoc, h]

/- The mixed cubic terms vanish for the pair of roots b and a + b.
   This is necessary when multiplying the degree-two exponentials. -/
private theorem exp2_add (h2 : half * 2 = 1) {A B : Op K} (h : A * B = B * A)
    (hab : A * (B * B) = 0) (hba : B * (A * A) = 0) :
    exp2 half (A + B) = exp2 half A * exp2 half B := by
  have hA : A * A * B = 0 := by
    rw [mul_assoc, h, ← mul_assoc, h, mul_assoc, hba]
  have hAB : A * A * (B * B) = 0 := by rw [← mul_assoc, hA, zero_mul]
  have hsum : (A + B) * (A + B) = A * A + B * B + (2 : K) • (A * B) := by
    rw [add_mul, mul_add, mul_add, ← h, two_smul]
    abel
  unfold exp2
  rw [hsum, smul_add, smul_add, half_two_smul h2]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    hAB, hab, hA, smul_zero, add_zero]
  abel

private theorem act_zero (K : Type) [CommRing K] (ha : Rt a) (hb : Rt b) (hip : ip a b = 1) :
    rootOp K a (rv K b) = 0 := by
  have hneg : b ≠ -a := by
    intro he
    rw [he, ip_neg_right, ip_self ha] at hip
    omega
  have hsum : ¬ Rt (a + b) := by
    rw [rt_add_iff ha hb]
    omega
  rw [rootOp_rv K ha hb, ite_eq_right hneg, ite_eq_right hsum]

private theorem mixed_zero (ha : Rt a) (hb : Rt b) (hip : ip a b = 1) (z u : K) :
    (z • rootOp K a) * ((u • rootOp K b) * (u • rootOp K b)) = 0 := by
  have h : rootOp K a * quad K b = 0 := by
    apply LinearMap.ext
    intro v
    change rootOp K a (coord v (-b) • rv K b) = 0
    rw [map_smul, act_zero K ha hb hip, smul_zero]
  rw [smul_mul_smul_comm u, rootOp_sq K hb, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h]
  simp only [smul_zero]

private theorem exp2_roots (h2 : half * 2 = 1) (ha : Rt a) (hb : Rt b) (hip : ip a b = 1)
    (hcomm : rootOp K a * rootOp K b = rootOp K b * rootOp K a) (z u : K) :
    exp2 half (z • rootOp K a + u • rootOp K b) = x a z * x b u := by
  have h : (z • rootOp K a) * (u • rootOp K b) = (u • rootOp K b) * (z • rootOp K a) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hcomm, mul_comm z]
  rw [exp2_add h2 h (mixed_zero ha hb hip z u)
    (mixed_zero hb ha ((ip_comm _ _).trans hip) u z), exp2_root h2 ha, exp2_root h2 hb]

private theorem act_rv (ha : Rt a) (hb : Rt b) (hneg : b ≠ -a) (z : K) :
    x a z (rv K b) = rv K b + if Rt (a + b) then (z * sign K a b) • rv K (a + b)
      else 0 := by
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hneg, coord_rv K b (rt_neg ha),
    ite_eq_right (Ne.symm hneg), zero_smul, smul_zero, add_zero]
  split
  · rw [smul_smul]
  · rw [smul_zero]

theorem root_swap (h2 : half * 2 = 1)
    (a b : L) (ha : Rt a) (hb : Rt b) (hneg : b ≠ -a) (z u : K) :
    x a z * x b u = if Rt (a + b) then
      x b u * x (a + b) (u * (z * sign K a b)) * x a z else x b u * x a z := by
  have h := root_intertwine h2 hb (x_ad_half h2 ha z (rv K b)) u
  rw [act_rv ha hb hneg] at h
  by_cases hc : Rt (a + b)
  · rw [ite_eq_left hc]
    have hip : ip b (a + b) = 1 := by
      rw [ip_add_right, ip_comm b a, (rt_add_iff ha hb).mp hc, ip_self hb]
      norm_num
    have hcomm := ad_bracket_ring (rv K b) (rv K (a + b))
    rw [ad_rv K hb, ad_rv K hc, act_zero K hb hc hip, ad_zero] at hcomm
    rw [ite_eq_left hc, ad_add, ad_smul, ad_rv K hb, ad_rv K hc,
      smul_add, smul_smul, exp2_roots h2 hb hc hip (sub_eq_zero.mp hcomm.symm)] at h
    exact h
  · rw [ite_eq_right hc]
    rw [ite_eq_right hc, add_zero, ad_rv K hb, exp2_root h2 hb] at h
    exact h

end TC.Change
