import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Positive
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.BruhatDefs
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RootAction
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Signs

noncomputable section
open scoped Classical
namespace EFC
namespace Reflection

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem exchange (P M : Module.End K V) (v w : V) (u z : K) (h : u * z = -1)
    (pv : P v = v + u • w) (pw : P w = w) (mv : M v = v) (mw : M w = w + z • v) :
    (P * M * P) v = u • w ∧ (P * M * P) w = z • v := by
  constructor
  · have hs : M (P v) = u • w := by
      rw [pv, map_add, mv, map_smul, mw, smul_add, smul_smul, h, neg_one_smul]
      abel
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hs, map_smul, pw]
  · rw [mul_apply_eq_comp, pw, mul_apply_eq_comp, mw, map_add, pw, map_smul, pv,
      smul_add, smul_smul, mul_comm z, h, neg_one_smul]
    abel

private theorem act_fixed {a b : L} (ha : Rt a) (hb : Rt b) (h : 0 ≤ ip a b) (t : K) :
    x a t (rv K b) = rv K b := by
  have hn : b ≠ -a := by
    intro he
    rw [he, ip_neg_right, ip_self ha] at h
    omega
  have hs : ¬ Rt (a + b) := by rw [rt_add_iff ha hb]; omega
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hn, ite_eq_right hs, coord_rv K b (rt_neg ha),
    ite_eq_right (Ne.symm hn), zero_smul, smul_zero, smul_zero, add_zero, add_zero]

private theorem act_raise {a b : L} (ha : Rt a) (hb : Rt b) (h : ip a b = -1) (t : K) :
    x a t (rv K b) = rv K b + (t * sign K a b) • rv K (a + b) := by
  have hn : b ≠ -a := by
    intro he
    rw [he, ip_neg_right, ip_self ha] at h
    omega
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hn, ite_eq_left ((rt_add_iff ha hb).mpr h),
    coord_rv K b (rt_neg ha), ite_eq_right (Ne.symm hn), zero_smul, smul_zero, add_zero, smul_smul]

private theorem act_pair (i : I) (t : K) (ht : t ≠ 0) {a : L} (ha : Rt a)
    (h : ip (base i) a = -1) :
    nRep (x (K := K)) i t (rv K a) = (t * sign K (base i) a) • rv K (base i + a) ∧
    nRep (x (K := K)) i t (rv K (base i + a)) =
      (t⁻¹ * sign K (-base i) (base i + a)) • rv K a := by
  have he := rt_base i
  have hb := (rt_add_iff he ha).mpr h
  have hp : ip (base i) (base i + a) = 1 := by rw [ip_add_right, ip_self he, h]; omega
  refine exchange (x (base i) t) (x (-base i) t⁻¹) _ _ _ _ ?_ (act_raise he ha h t)
    (act_fixed he hb (by omega) t) (act_fixed (rt_neg he) ha ?_ t⁻¹) ?_
  · rw [mul_mul_mul_comm, mul_inv_cancel₀ ht, one_mul, sign_mul_neg_add K he]
  · rw [ip_neg_left, h]
    omega
  · have hm : ip (-base i) (base i + a) = -1 := by rw [ip_neg_left, hp]
    rw [act_raise (rt_neg he) hb hm, neg_add_cancel_left]

private theorem act_minus {a : L} (ha : Rt a) (t : K) :
    x a t (rv K (-a)) = rv K (-a) - t • cor K a + t ^ 2 • rv K a := by
  rw [x_apply, rootOp_rv K ha (rt_neg ha), ite_eq_left rfl, coord_rv K _ (rt_neg ha),
    ite_eq_left rfl, one_smul, smul_neg, sub_eq_add_neg]

private theorem act_plus {a : L} (ha : Rt a) (t : K) :
    x (-a) t (rv K a) = rv K a + t • cor K a + t ^ 2 • rv K (-a) := by
  simpa only [neg_neg, cor_neg, smul_neg, sub_neg_eq_add] using act_minus (rt_neg ha) t

private theorem act_cart (a : L) (t : K) (h : I → K) :
    x a t (cart h) = cart h - (t * charge a h) • rv K a := by
  rw [x_apply, rootOp_cart, coord_cart, zero_smul, smul_zero, add_zero, smul_smul,
    mul_neg, neg_smul, sub_eq_add_neg]

private theorem act_cor {a : L} (ha : Rt a) (t : K) :
    x a t (cor K a) = cor K a - (t * 2) • rv K a := by
  have hc : cart (cor K a).1 = cor K a := rfl
  simpa only [hc, charge_cor, ip_self ha, Int.cast_ofNat] using act_cart a t (cor K a).1

private theorem act_neg_cor {a : L} (ha : Rt a) (t : K) :
    x (-a) t (cor K a) = cor K a + (t * 2) • rv K (-a) := by
  have hc : cart (cor K a).1 = cor K a := rfl
  simpa only [hc, charge_cor, ip_neg_left, ip_self ha, Int.cast_neg, Int.cast_ofNat,
    mul_neg, neg_smul, sub_neg_eq_add] using act_cart (-a) t (cor K a).1

private theorem act_self {a : L} (ha : Rt a) (t : K) :
    x a t (rv K a) = rv K a :=
  act_fixed ha ha (by rw [ip_self ha]; omega) t

private theorem rep_pos (i : I) (t : K) (ht : t ≠ 0) :
    nRep (x (K := K)) i t (rv K (base i)) = (t⁻¹) ^ 2 • rv K (-base i) := by
  have he := rt_base i
  rw [nRep, mul_apply_eq_comp, act_self he, mul_apply_eq_comp, act_plus he,
    map_add, map_add, map_smul, map_smul, act_self he, act_cor he, act_minus he]
  match_scalars <;> field_simp <;> ring

private theorem rep_neg (i : I) (t : K) (ht : t ≠ 0) :
    nRep (x (K := K)) i t (rv K (-base i)) = t ^ 2 • rv K (base i) := by
  have he := rt_base i
  have hs : x (-base i) t⁻¹ (x (base i) t (rv K (-base i))) = t ^ 2 • rv K (base i) := by
    rw [act_minus he, map_add, map_sub, map_smul, map_smul, act_self (rt_neg he),
      act_neg_cor he, act_plus he]
    match_scalars <;> field_simp <;> ring
  rw [nRep, mul_apply_eq_comp, mul_apply_eq_comp, hs, map_smul, act_self he]

private theorem rep_cart (i : I) (t : K) (ht : t ≠ 0) (h : I → K) :
    nRep (x (K := K)) i t (cart h) = cart h - charge (base i) h • cor K (base i) := by
  have he := rt_base i
  have hs : x (-base i) t⁻¹ (x (base i) t (cart h)) =
      cart h - charge (base i) h • cor K (base i) - (t * charge (base i) h) • rv K (base i) := by
    rw [act_cart, map_sub, map_smul, act_cart, charge_neg_left, act_plus he]
    match_scalars <;> field_simp
    ring
  rw [nRep, mul_apply_eq_comp, mul_apply_eq_comp, hs, map_sub, map_sub,
    map_smul, map_smul, act_cart, act_cor he, act_self he]
  module

end Reflection

theorem nRep_rv {K : Type} [Field K] [CharP K 3] (i : I) (t : K) (ht : t ≠ 0)
    (a : L) (ha : Rt a) :
    ∃ u : K, u ≠ 0 ∧ nRep (x (K := K)) i t (rv K a) =
      u • rv K (EFC.refl (base i) a) := by
  have he := rt_base i
  by_cases hp : a = base i
  · subst a
    have hr : EFC.refl (base i) (base i) = -base i := by
      rw [EFC.refl, ip_self he, show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    rw [hr]
    exact ⟨(t⁻¹)^2, pow_ne_zero _ (inv_ne_zero ht), Reflection.rep_pos i t ht⟩
  by_cases hm : a = -base i
  · subst a
    have hr : EFC.refl (base i) (-base i) = base i := by
      rw [EFC.refl, ip_neg_right, ip_self he, neg_smul,
        show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    rw [hr]
    exact ⟨t^2, pow_ne_zero _ ht, Reflection.rep_neg i t ht⟩
  have hb := ip_bound he ha hp hm
  have hc : ip (base i) a = -1 ∨ ip (base i) a = 0 ∨ ip (base i) a = 1 := by omega
  rcases hc with h | h | h
  · have hr : EFC.refl (base i) a = base i + a := by
      rw [EFC.refl, h, neg_smul, one_smul, sub_neg_eq_add, add_comm]
    rw [hr]
    exact ⟨_, mul_ne_zero ht (sign_ne_zero K _ _), (Reflection.act_pair i t ht ha h).1⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [EFC.refl, h, zero_smul, sub_zero, one_smul, nRep, mul_apply_eq_comp,
      mul_apply_eq_comp, Reflection.act_fixed he ha (by omega),
      Reflection.act_fixed (rt_neg he) ha (by rw [ip_neg_left, h]; omega),
      Reflection.act_fixed he ha (by omega)]
  · have hr : EFC.refl (base i) a = a - base i := by rw [EFC.refl, h, one_smul]
    have hsub : Rt (a - base i) := (rt_sub_iff ha he).mpr ((ip_comm _ _).trans h)
    have hs : ip (base i) (a - base i) = -1 := by rw [ip_sub_right, ip_self he, h]; omega
    have ht' := (Reflection.act_pair i t ht hsub hs).2
    rw [add_sub_cancel] at ht'
    rw [hr]
    exact ⟨_, mul_ne_zero (inv_ne_zero ht) (sign_ne_zero K _ _), ht'⟩

theorem nRep_cart {K : Type} [Field K] [CharP K 3] (i : I) (t : K) (ht : t ≠ 0)
    (h : I → K) : ∃ g : I → K, nRep (x (K := K)) i t (cart h) = cart g := by
  rw [Reflection.rep_cart i t ht h]
  refine ⟨h - charge (base i) h • (cor K (base i)).1, ?_⟩
  apply Prod.ext
  · rfl
  · simp [cor, cart]

end EFC
