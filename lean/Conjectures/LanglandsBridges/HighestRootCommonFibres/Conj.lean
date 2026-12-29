import Conjectures.LanglandsBridges.HighestRootCommonFibres.Model
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Jacobi
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Positive

/- Adapted from E8IntegralCartanObstruction.Conjugate by blhqqqqq
   (Goldbach Proofs, Apache-2.0, revision 0432656b9dbf).
   We work on the E8 lattice, with two invertible for the group identities. -/
noncomputable section
open scoped Classical
namespace HRC
open EIC

variable {K : Type} [Field K] [NeZero (2 : K)] {a : L}

omit [NeZero (2 : K)] in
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

private theorem quadratic_coeff (d q b c f : Op K) (hs : d * d = (2 : K) • q)
    (hc : c = d * b - b * d) (hf : (2 : K) • f = d * c - c * d) :
    q * b = b * q + c * d + f := by
  have ht : (2 : K) ≠ 0 := NeZero.ne _
  apply (smul_right_inj ht).mp
  rw [smul_add, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hs, hf,
    two_smul K (c * d), hc]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

omit [NeZero (2 : K)] in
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

theorem x_ad (ha : Rt a) (z : K) (v : Space K) :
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
    (quadratic_coeff _ _ _ _ _ (rootOp_sq K ha) (hd v) hq)
    (cubic_coeff ha v) h₄

end HRC
