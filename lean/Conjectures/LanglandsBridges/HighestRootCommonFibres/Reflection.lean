import Conjectures.LanglandsBridges.HighestRootCommonFibres.Conj
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Signs

/- Adapted from E7RegularLegIntegralLattices.Weyl by blhqqqqq
   (Goldbach Proofs, Apache-2.0, revision 0432656b9dbf).
   We work on the E8 lattice, with two invertible for the group identities. -/
noncomputable section
open scoped Classical
namespace HRC
open EIC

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

private theorem act_pair {r : L} (he : Rt r) (t : K) (ht : t ≠ 0) {a : L} (ha : Rt a)
    (h : ip r a = -1) :
    rep r t (rv K a) = (t * sign K r a) • rv K (r + a) ∧
    rep r t (rv K (r + a)) =
      (t⁻¹ * sign K (-r) (r + a)) • rv K a := by
  have hb := (rt_add_iff he ha).mpr h
  have hp : ip r (r + a) = 1 := by rw [ip_add_right, ip_self he, h]; omega
  refine exchange (x r t) (x (-r) t⁻¹) _ _ _ _ ?_ (act_raise he ha h t)
    (act_fixed he hb (by omega) t) (act_fixed (rt_neg he) ha ?_ t⁻¹) ?_
  · rw [mul_mul_mul_comm, mul_inv_cancel₀ ht, one_mul, sign_mul_neg_add K he]
  · rw [ip_neg_left, h]
    omega
  · have hm : ip (-r) (r + a) = -1 := by rw [ip_neg_left, hp]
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

private theorem rep_pos {r : L} (he : Rt r) (t : K) (ht : t ≠ 0) :
    rep r t (rv K r) = (t⁻¹) ^ 2 • rv K (-r) := by
  rw [rep, mul_apply_eq_comp, act_self he, mul_apply_eq_comp, act_plus he,
    map_add, map_add, map_smul, map_smul, act_self he, act_cor he, act_minus he]
  match_scalars <;> field_simp <;> ring

private theorem rep_neg {r : L} (he : Rt r) (t : K) (ht : t ≠ 0) :
    rep r t (rv K (-r)) = t ^ 2 • rv K r := by
  have hs : x (-r) t⁻¹ (x r t (rv K (-r))) = t ^ 2 • rv K r := by
    rw [act_minus he, map_add, map_sub, map_smul, map_smul, act_self (rt_neg he),
      act_neg_cor he, act_plus he]
    match_scalars <;> field_simp <;> ring
  rw [rep, mul_apply_eq_comp, mul_apply_eq_comp, hs, map_smul, act_self he]

private theorem cart_action {r : L} (he : Rt r) (t : K) (ht : t ≠ 0) (h : I → K) :
    rep r t (cart h) = cart h - charge r h • cor K r := by
  have hs : x (-r) t⁻¹ (x r t (cart h)) =
      cart h - charge r h • cor K r - (t * charge r h) • rv K r := by
    rw [act_cart, map_sub, map_smul, act_cart, charge_neg_left, act_plus he]
    match_scalars <;> field_simp
    ring
  rw [rep, mul_apply_eq_comp, mul_apply_eq_comp, hs, map_sub, map_sub,
    map_smul, map_smul, act_cart, act_cor he, act_self he]
  module

private theorem sign_pm (K : Type) [Field K] (a b : L) :
    sign K a b = 1 ∨ sign K a b = -1 := by
  unfold sign
  split <;> simp

end Reflection

/-- The sign of the image of a root vector is independent of the torus parameter. -/
theorem rep_rv {K : Type} [Field K] {a b : L} (ha : Rt a) (hb : Rt b) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ ∀ t : K, t ≠ 0 →
      rep a t (rv K b) = (s * t ^ (-ip a b)) • rv K (EIC.refl a b) := by
  by_cases hp : b = a
  · subst b
    have hr : EIC.refl a a = -a := by
      rw [EIC.refl, ip_self ha, show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
    rw [Reflection.rep_pos ha t ht, hr, ip_self ha, one_mul, zpow_neg, zpow_ofNat, inv_pow]
  by_cases hm : b = -a
  · subst b
    have hr : EIC.refl a (-a) = a := by
      rw [EIC.refl, ip_neg_right, ip_self ha, neg_smul, show (2 : ℤ) = 1 + 1 by norm_num]
      rw [add_smul, one_smul]
      abel
    refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
    rw [Reflection.rep_neg ha t ht, hr, ip_neg_right, ip_self ha, neg_neg, one_mul, zpow_ofNat]
  have hbound := ip_bound ha hb hp hm
  have hc : ip a b = -1 ∨ ip a b = 0 ∨ ip a b = 1 := by omega
  rcases hc with h | h | h
  · refine ⟨sign K a b, Reflection.sign_pm K _ _, fun t ht => ?_⟩
    have hr : EIC.refl a b = a + b := by
      rw [EIC.refl, h, neg_smul, one_smul, sub_neg_eq_add, add_comm]
    rw [(Reflection.act_pair ha t ht hb h).1, hr, h, neg_neg, zpow_one, mul_comm]
  · refine ⟨1, Or.inl rfl, fun t _ => ?_⟩
    rw [EIC.refl, h, zero_smul, sub_zero, neg_zero, zpow_zero, one_mul, one_smul, rep,
      mul_apply_eq_comp, mul_apply_eq_comp, Reflection.act_fixed ha hb (by omega),
      Reflection.act_fixed (rt_neg ha) hb (by rw [ip_neg_left, h]; omega),
      Reflection.act_fixed ha hb (by omega)]
  · refine ⟨sign K (-a) b, Reflection.sign_pm K _ _, fun t ht => ?_⟩
    have hr : EIC.refl a b = b - a := by rw [EIC.refl, h, one_smul]
    have hsub : Rt (b - a) := (rt_sub_iff hb ha).mpr ((ip_comm _ _).trans h)
    have hs : ip a (b - a) = -1 := by rw [ip_sub_right, ip_self ha, h]; omega
    have ht' := (Reflection.act_pair ha t ht hsub hs).2
    rw [add_sub_cancel] at ht'
    rw [ht', hr, h, zpow_neg_one, mul_comm]

theorem rep_cart {K : Type} [Field K] {a : L} {z : K}
    (ha : Rt a) (hz : z ≠ 0) (h : I → K) :
    rep a z (cart h) = cart h - charge a h • cor K a :=
  Reflection.cart_action ha z hz h

namespace GroupComm

variable {K : Type} [Field K] {a b : L}

private theorem two_nz (K : Type) [Field K] [NeZero (2 : K)] : (2 : K) ≠ 0 := NeZero.ne _

private def exp2 (A : Op K) : Op K := 1 + A + (2 : K)⁻¹ • (A * A)

private theorem exp2_root [NeZero (2 : K)] (ha : Rt a) (z : K) :
    exp2 (z • rootOp K a) = x a z := by
  rw [exp2, x, smul_mul_smul_comm, rootOp_sq K ha, ← sq,
    smul_comm (z ^ 2) (2 : K), inv_smul_smul₀ (two_nz K)]

private theorem exp2_intertwine {g A B : Op K} (h : g * A = B * g) :
    g * exp2 A = exp2 B * g := by
  have hs : g * (A * A) = B * B * g := by
    rw [← mul_assoc, h, mul_assoc, h, ← mul_assoc]
  simp only [exp2, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hs, h]

private theorem root_intertwine [NeZero (2 : K)] (ha : Rt a) {g : Op K} {v : Space K}
    (h : g * ad (rv K a) = ad v * g) (z : K) :
    g * x a z = exp2 (z • ad v) * g := by
  rw [← exp2_root ha, ← ad_rv K ha]
  apply exp2_intertwine
  rw [mul_smul_comm, smul_mul_assoc, h]

/- The mixed cubic terms vanish for the pair of roots b and a + b.
   This is necessary when multiplying the degree-two exponentials. -/
private theorem exp2_add [NeZero (2 : K)] {A B : Op K} (h : A * B = B * A)
    (hab : A * (B * B) = 0) (hba : B * (A * A) = 0) :
    exp2 (A + B) = exp2 A * exp2 B := by
  have hA : A * A * B = 0 := by
    rw [mul_assoc, h, ← mul_assoc, h, mul_assoc, hba]
  have hAB : A * A * (B * B) = 0 := by rw [← mul_assoc, hA, zero_mul]
  have hsum : (A + B) * (A + B) = A * A + B * B + (2 : K) • (A * B) := by
    rw [add_mul, mul_add, mul_add, ← h, two_smul]
    abel
  unfold exp2
  rw [hsum, smul_add, smul_add, inv_smul_smul₀ (two_nz K)]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    hAB, hab, hA, smul_zero, add_zero]
  abel

private theorem act_zero (K : Type) [Field K] (ha : Rt a) (hb : Rt b) (hip : ip a b = 1) :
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

private theorem exp2_roots [NeZero (2 : K)] (ha : Rt a) (hb : Rt b) (hip : ip a b = 1)
    (hcomm : rootOp K a * rootOp K b = rootOp K b * rootOp K a) (z u : K) :
    exp2 (z • rootOp K a + u • rootOp K b) = x a z * x b u := by
  have h : (z • rootOp K a) * (u • rootOp K b) = (u • rootOp K b) * (z • rootOp K a) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hcomm, mul_comm z]
  rw [exp2_add h (mixed_zero ha hb hip z u)
    (mixed_zero hb ha ((ip_comm _ _).trans hip) u z), exp2_root ha, exp2_root hb]

private theorem act_rv (ha : Rt a) (hb : Rt b) (hneg : b ≠ -a) (z : K) :
    x a z (rv K b) = rv K b + if Rt (a + b) then (z * sign K a b) • rv K (a + b)
      else 0 := by
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hneg, coord_rv K b (rt_neg ha),
    ite_eq_right (Ne.symm hneg), zero_smul, smul_zero, add_zero]
  split
  · rw [smul_smul]
  · rw [smul_zero]

private theorem mul_ad {g h : Op K}
    (hg : ∀ v, g * ad v = ad (g v) * g) (hh : ∀ v, h * ad v = ad (h v) * h)
    (v : Space K) : g * h * ad v = ad ((g * h) v) * (g * h) := by
  rw [mul_apply_eq_comp, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]

private theorem rep_conj [NeZero (2 : K)] {c : L} {z t : K} (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hv : rep a z (rv K b) = t • rv K c) (u : K) :
    rep a z * x b u = x c (u * t) * rep a z := by
  have hrep (v : Space K) : rep a z * ad v = ad (rep a z v) * rep a z :=
    mul_ad (mul_ad (x_ad ha z) (x_ad (rt_neg ha) z⁻¹)) (x_ad ha z) v
  rw [root_intertwine hb (hrep _), hv, ad_smul, ad_rv K hc, smul_smul, exp2_root hc]

end GroupComm

open GroupComm

theorem rep_x {K : Type} [Field K] [NeZero (2 : K)] {a b : L} {z : K}
    (ha : Rt a) (hz : z ≠ 0) (hb : Rt b) (u : K) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧
      rep a z * x b u = x (EIC.refl a b) (u * (s * z ^ (-ip a b))) * rep a z := by
  obtain ⟨s, hs, hv⟩ := rep_rv (K := K) ha hb
  exact ⟨s, hs, rep_conj ha hb (rt_refl ha hb) (hv z hz) u⟩

theorem rep_x_self {K : Type} [Field K] [NeZero (2 : K)] {a : L} {z : K}
    (ha : Rt a) (hz : z ≠ 0) (u : K) :
    rep a z * x a u = x (-a) (u * z ^ (-2 : ℤ)) * rep a z := by
  rw [zpow_neg, zpow_ofNat, ← inv_pow]
  exact rep_conj ha ha (rt_neg ha) (Reflection.rep_pos ha z hz) u

theorem x_comm {K : Type} [Field K] [NeZero (2 : K)]
    {a b : L} (ha : Rt a) (hb : Rt b) (hneg : b ≠ -a) (z u : K) :
    x a z * x b u = x b u * x a z ∨
      (Rt (a + b) ∧ x a z * x b u = x b u * x (a + b) (u * (z * sign K a b)) * x a z) := by
  have h := root_intertwine hb (x_ad ha z (rv K b)) u
  rw [act_rv ha hb hneg] at h
  by_cases hc : Rt (a + b)
  · refine Or.inr ⟨hc, ?_⟩
    have hip : ip b (a + b) = 1 := by
      rw [ip_add_right, ip_comm b a, (rt_add_iff ha hb).mp hc, ip_self hb]
      norm_num
    have hcomm := ad_bracket_ring (rv K b) (rv K (a + b))
    rw [ad_rv K hb, ad_rv K hc, act_zero K hb hc hip, ad_zero] at hcomm
    rw [ite_eq_left hc, ad_add, ad_smul, ad_rv K hb, ad_rv K hc,
      smul_add, smul_smul, exp2_roots hb hc hip (sub_eq_zero.mp hcomm.symm)] at h
    exact h
  · left
    rw [ite_eq_right hc, add_zero, ad_rv K hb, exp2_root hb] at h
    exact h

end HRC
