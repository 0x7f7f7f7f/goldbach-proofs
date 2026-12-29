import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RootAction

noncomputable section
open scoped Classical
namespace EFC

private theorem opp_ne_self {a : L} (ha : Rt a) : -a ≠ a := by
  intro h
  have hi := ip_neg_left a a
  rw [h, ip_self ha] at hi
  omega

private theorem coord_nonpos {K : Type} [CommRing K] {a b : L}
    (ha : Rt a) (hb : Rt b) (h : ip b a ≤ 0) (v : Space K) :
    coord (rootOp K a v) b = 0 := by
  have hn : b ≠ a := by
    intro e
    rw [e, ip_self ha] at h
    omega
  have hm : ¬ Rt (b - a) := by
    rw [rt_sub_iff hb ha]
    omega
  rw [coord_rootOp a v hb, ite_eq_right hn, coord_not _ hm, mul_zero, zero_add]

private theorem coord_opp {K : Type} [CommRing K] {a : L} (ha : Rt a) (v : Space K) :
    coord (rootOp K a v) (-a) = 0 := by
  apply coord_nonpos ha (rt_neg ha) _ v
  rw [ip_neg_left, ip_self ha]
  omega

theorem rootOp_sq (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    rootOp K a * rootOp K a = (2 : K) • quad K a := by
  apply LinearMap.ext
  intro v
  change rootOp K a (rootOp K a v) = (2 : K) • (coord v (-a) • rv K a)
  apply space_ext
  · intro i
    change -(coord (rootOp K a v) (-a) * (a i : K)) = 2 * (coord v (-a) * 0)
    rw [coord_opp ha]
    ring
  · intro b hb
    have hstep : coord (rootOp K a v) (b - a) = 0 := by
      by_cases h : Rt (b - a)
      · apply coord_nonpos ha h _ v
        rw [ip_sub_left, (rt_sub_iff hb ha).mp h, ip_self ha]
        omega
      · exact coord_not _ h
    have hc : (rootOp K a v).1 = (-coord v (-a)) • (cor K a).1 := by
      funext i
      exact (neg_mul _ _).symm
    rw [coord_rootOp a _ hb, hstep, hc, charge_smul, charge_cor, ip_self ha,
      Int.cast_ofNat, coord_smul, coord_smul, coord_rv K a hb]
    split <;> ring

theorem rootOp_quad (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    rootOp K a * quad K a = 0 := by
  have hn : ¬ Rt (a + a) := by
    rw [rt_add_iff ha ha, ip_self ha]
    omega
  apply LinearMap.ext
  intro v
  change rootOp K a (coord v (-a) • rv K a) = 0
  rw [map_smul, rootOp_rv K ha ha, ite_eq_right (opp_ne_self ha).symm, ite_eq_right hn, smul_zero]

theorem quad_rootOp (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    quad K a * rootOp K a = 0 := by
  apply LinearMap.ext
  intro v
  change coord (rootOp K a v) (-a) • rv K a = 0
  rw [coord_opp ha, zero_smul]

theorem quad_quad (K : Type) [CommRing K] {a : L} (ha : Rt a) :
    quad K a * quad K a = 0 := by
  apply LinearMap.ext
  intro v
  change coord (coord v (-a) • rv K a) (-a) • rv K a = 0
  rw [coord_smul, coord_rv K a (rt_neg ha), ite_eq_right (opp_ne_self ha), mul_zero, zero_smul]

theorem x_zero (K : Type) [CommRing K] (a : L) : x a (0 : K) = 1 := by
  simp [x]

theorem x_add {K : Type} [CommRing K] (a : L) (ha : Rt a) (t u : K) :
    x a t * x a u = x a (t + u) := by
  simp only [x, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, rootOp_sq K ha,
    rootOp_quad K ha, quad_rootOp K ha, quad_quad K ha, smul_zero, add_zero, smul_smul]
  rw [show (t + u) ^ 2 = t ^ 2 + u ^ 2 + t * u * 2 by ring]
  simp only [add_smul]
  abel

end EFC
