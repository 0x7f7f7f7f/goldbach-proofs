import Conjectures.LanglandsBridges.HighestRootCommonFibres.Model
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Ad
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.RootAction

/- Adapted from E7RegularLegIntegralLattices.Torus by blhqqqqq
   (Goldbach Proofs, Apache-2.0, revision 0432656b9dbf).
   We work on the E8 lattice, with two invertible for the group identities. -/
noncomputable section
open scoped Classical
namespace HRC
open EIC

variable {K : Type} [Field K] {b : L} {z u : K}

theorem tor_rv (a : L) (z : K) (_hb : Rt b) : tor a z (rv K b) = z ^ ip a b • rv K b := by
  apply Prod.ext
  · simp [tor, rv]
  · funext c
    by_cases h : c.val = b <;> simp [tor, rv, h]

theorem tor_cart (a : L) (z : K) (h : I → K) : tor a z (cart h) = cart h := by
  apply Prod.ext
  · rfl
  · funext c
    simp [tor, cart]

theorem coord_tor (a : L) (z : K) (v : Space K) (b : L) :
    coord (tor a z v) b = z ^ ip a b * coord v b := by
  by_cases h : Rt b
  · rw [coord_rt _ h, coord_rt _ h]
    rfl
  · rw [coord_not _ h, coord_not _ h, mul_zero]

theorem tor_mul (a : L) (_hz : z ≠ 0) (_hu : u ≠ 0) : tor a z * tor a u = tor a (z*u) := by
  apply LinearMap.ext
  intro v
  refine Prod.ext rfl (funext fun b => ?_)
  change z ^ ip a b.val * (u ^ ip a b.val * v.2 b) = (z*u) ^ ip a b.val * v.2 b
  rw [mul_zpow, mul_assoc]

theorem tor_comm (a b : L) (z u : K) : tor a z * tor b u = tor b u * tor a z := by
  apply LinearMap.ext
  intro v
  exact Prod.ext rfl (funext fun c => mul_left_comm (z ^ ip a c.val) (u ^ ip b c.val) (v.2 c))

theorem tor_one (a : L) : tor a (1 : K) = 1 := by
  apply LinearMap.ext
  intro v
  refine Prod.ext rfl (funext fun b => ?_)
  change (1 : K) ^ ip a b.val * v.2 b = v.2 b
  rw [one_zpow, one_mul]

theorem tor_add (a b : L) (hz : z ≠ 0) : tor (a+b) z = tor a z * tor b z := by
  apply LinearMap.ext
  intro v
  refine Prod.ext rfl (funext fun c => ?_)
  change z ^ ip (a+b) c.val * v.2 c = z ^ ip a c.val * (z ^ ip b c.val * v.2 c)
  rw [ip_add_left, zpow_add₀ hz, mul_assoc]

theorem tor_zpow (a : L) (_hz : z ≠ 0) (i : ℤ) : tor a (z^i) = tor (i • a) z := by
  apply LinearMap.ext
  intro v
  refine Prod.ext rfl (funext fun b => ?_)
  change (z^i) ^ ip a b.val * v.2 b = z ^ ip (i • a) b.val * v.2 b
  rw [ip_smul_left, zpow_mul]

theorem tor_zero (z : K) : tor 0 z = 1 := by
  apply LinearMap.ext
  intro v
  refine Prod.ext rfl (funext fun b => ?_)
  change z ^ ip 0 b.val * v.2 b = v.2 b
  rw [ip_zero_left, zpow_zero, one_mul]

theorem tor_rootOp (a : L) (hz : z ≠ 0) (b : L) (v : Space K) :
    tor a z (rootOp K b v) = z ^ ip a b • rootOp K b (tor a z v) := by
  apply space_ext
  · intro i
    change -(coord v (-b) * (b i : K)) = z ^ ip a b * -(coord (tor a z v) (-b) * (b i : K))
    rw [coord_tor, mul_neg, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hz, ip_neg_right]
    rw [add_neg_cancel, zpow_zero, one_mul]
  · intro c hc
    rw [coord_tor, coord_rootOp _ _ hc, coord_smul, coord_rootOp _ _ hc, coord_tor]
    have h : (tor a z v).1 = v.1 := rfl
    rw [h, mul_add, mul_add]
    congr 1
    · split
      · subst c
        rfl
      · rw [mul_zero, mul_zero]
    · rw [mul_left_comm (z ^ ip a b), ← mul_assoc (z ^ ip a b), ← zpow_add₀ hz,
        ip_sub_right, add_sub_cancel, mul_left_comm]

theorem tor_x (a : L) (hz : z ≠ 0) (hb : Rt b) (u : K) :
    tor a z * x b u = x b (z ^ ip a b * u) * tor a z := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, x_apply, x_apply, map_add, map_add,
    map_smul, tor_rootOp a hz, smul_smul, mul_comm u, map_smul, map_smul, tor_rv a z hb,
    coord_tor, smul_smul, smul_smul, smul_smul]
  congr 2
  have he : z ^ ip a b * z ^ ip a (-b) = 1 := by
    rw [← zpow_add₀ hz, ip_neg_right, add_neg_cancel, zpow_zero]
  linear_combination -(u ^ 2 * coord v (-b) * z ^ ip a b) * he

end HRC
