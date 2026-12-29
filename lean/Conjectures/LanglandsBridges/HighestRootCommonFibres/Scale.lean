import Conjectures.LanglandsBridges.HighestRootCommonFibres.Torus

/- The scaling identities use the method of Integral in
   E7RegularLegIntegralLattices, blhqqqqq (Goldbach Proofs,
   Apache-2.0, revision 0432656b9dbf), on the E8 root spaces. -/
noncomputable section
open scoped Classical
namespace HRC
open EIC
open ERL (F Intg Level tau tau_ne)
variable {k : Type} [Field k] {K : Type} [Field K] {a : L}

theorem coord_scale (m : L) (v : Space (F k)) (b : L) :
    coord (scale k m v) b = tau k ^ (-ip m b) * coord v b := by
  rw [scale, coord_tor, ip_neg_left]

theorem reg_scale (m : L) (v : Space (F k)) :
    reg (scale k m v) ↔ (∀ i, Intg (v.1 i)) ∧ ∀ b, Rt b → Level (ip m b) (coord v b) := by
  simp only [reg, coord_scale, Level]
  rfl

theorem scale_x (m : L) (ha : Rt a) (z : F k) :
    scale k m * x a z = x a (tau k ^ (-ip m a) * z) * scale k m := by
  rw [scale, tor_x (-m) (tau_ne k) ha, ip_neg_left]

theorem scale_comm (m : L) (ha : Rt a) (h : ip m a = 0) (z : F k) :
    scale k m * x a z = x a z * scale k m := by
  rw [scale_x m ha, h, neg_zero, zpow_zero, one_mul]

theorem scale_add (k : Type) [Field k] (a b : L) :
    scale k (a + b) = scale k a * scale k b := by
  rw [scale, neg_add, tor_add _ _ (tau_ne k)]
  rfl

theorem scale_zero (k : Type) [Field k] : scale k 0 = 1 := by
  rw [scale, neg_zero, tor_zero]

theorem scale_tor (m a : L) (z : F k) :
    scale k m * tor a z = tor a z * scale k m :=
  tor_comm _ _ _ _

theorem tor_ad (a : L) {z : K} (hz : z ≠ 0) (v : Space K) :
    tor a z * ad v = ad (tor a z v) * tor a z := by
  have ht : tor a z * torOp v.1 = torOp (tor a z v).1 * tor a z := by
    apply LinearMap.ext
    intro w
    refine Prod.ext rfl (funext fun b => ?_)
    exact mul_left_comm _ _ _
  rw [ad,ad,mul_add,add_mul,ht,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  apply LinearMap.ext
  intro w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, map_smul, tor_rootOp a hz,
    LinearMap.smul_apply, smul_smul, mul_comm]
  rfl

theorem scale_ad (k : Type) [Field k] (a : L) (v : Space (F k)) :
    scale k a * ad v = ad (scale k a v) * scale k a :=
  tor_ad _ (tau_ne k) v

end HRC
