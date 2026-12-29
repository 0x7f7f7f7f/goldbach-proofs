import Conjectures.LanglandsBridges.HighestRootCommonFibres.Reflection
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Torus

/- Adapted from E7RegularLegIntegralLattices.RankOne and TorusRep by blhqqqqq
   (Goldbach Proofs, Apache-2.0, revision 0432656b9dbf).
   We work on the E8 lattice, with two invertible for the group identities. -/
noncomputable section
open scoped Classical
namespace HRC
open EIC

variable {K : Type} [Field K] {a : L} {z u : K}

private theorem rank_right (ha : Rt a) (z : K) :
    rep a z * x a (-z) = x a z * x (-a) z⁻¹ := by
  rw [rep, mul_assoc, x_add a ha, add_neg_cancel, x_zero, mul_one]

theorem rep_inverse (ha : Rt a) (z : K) : rep a z * rep a (-z) = 1 := by
  change rep a z * (x a (-z) * x (-a) (-z)⁻¹ * x a (-z)) = 1
  rw [inv_neg, ← mul_assoc, ← mul_assoc, rank_right ha, mul_assoc (x a z),
    x_add _ (rt_neg ha), add_neg_cancel, x_zero, mul_one, x_add a ha, add_neg_cancel, x_zero]

private theorem rank_ratio (ha : Rt a) (hz : z ≠ 0) (hu : u ≠ 0) :
    rep a z = tor a (-z / u) * rep a (-u) := by
  apply op_ext
  · intro h
    rw [mul_apply_eq_comp, rep_cart ha hz, rep_cart ha (neg_ne_zero.mpr hu),
      map_sub, map_smul, cor, tor_cart, tor_cart]
  · intro b hb
    have hi : ip a (EIC.refl a b) = -ip a b := by
      rw [EIC.refl, ip_sub_right, ip_smul_right, ip_self ha]
      ring
    have ht : -u * (-z / u) = z := by field_simp
    obtain ⟨s, _, hv⟩ := rep_rv (K := K) ha hb
    rw [mul_apply_eq_comp, hv z hz, hv (-u) (neg_ne_zero.mpr hu), map_smul,
      tor_rv _ _ (rt_refl ha hb), smul_smul, hi, mul_assoc, ← mul_zpow, ht]

theorem rep_mul (ha : Rt a) (hz : z ≠ 0) (hu : u ≠ 0) :
    rep a z * rep a u = tor a (-z / u) := by
  have hi := rep_inverse ha (-u)
  rw [neg_neg] at hi
  rw [rank_ratio ha hz hu, mul_assoc, hi, mul_one]

variable [NeZero (2 : K)]

theorem x_rep (ha : Rt a) (hz : z ≠ 0) (hu : u ≠ 0) :
    x a z * rep a u = x (-a) (-z⁻¹) * tor a (-z / u) * x a (-(u ^ 2) / z) := by
  have h₁ : -z * z ^ (-2 : ℤ) = -z⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have h₂ : -(u ^ 2) / z * u ^ (-2 : ℤ) = -z⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have h₃ := rep_x_self ha hz (-z)
  rw [h₁, rank_right ha] at h₃
  rw [← rep_mul ha hz hu, mul_assoc _ (rep a z * rep a u), mul_assoc (rep a z),
    rep_x_self ha hu, h₂, ← mul_assoc (rep a z), ← mul_assoc, ← mul_assoc, ← h₃,
    mul_assoc (x a z), x_add _ (rt_neg ha), add_neg_cancel, x_zero, mul_one]

theorem gauss (ha : Rt a) (z u : K) (h : 1 - z * u ≠ 0) :
    x (-a) z * x a u =
      x a (u / (1 - z * u)) * tor a (1 - z * u)⁻¹ * x (-a) (z / (1 - z * u)) := by
  by_cases hu : u = 0
  · subst u
    simp only [x_zero, mul_zero, sub_zero, inv_one, tor_one, div_one, one_mul, mul_one]
  have hr : z - u⁻¹ ≠ 0 := by
    intro he
    apply h
    rw [sub_eq_zero.mp he, inv_mul_cancel₀ hu, sub_self]
  have he : x a u = x (-a) (-u⁻¹) * rep (-a) u⁻¹ * x (-a) (-u⁻¹) := by
    rw [mul_assoc, rank_right (rt_neg ha), neg_neg, inv_inv, ← mul_assoc,
      x_add _ (rt_neg ha), neg_add_cancel, x_zero, one_mul]
  have h₂ : -(z - u⁻¹) / u⁻¹ = 1 - z * u := by field_simp; ring
  have h₁ : -(z - u⁻¹)⁻¹ = u / (1 - z * u) := by
    rw [← h₂, div_div_eq_mul_div, mul_inv_cancel₀ hu, one_div, inv_neg]
  have h₃ : -(u⁻¹ ^ 2) / (z - u⁻¹) + -u⁻¹ = z / (1 - z * u) := by
    rw [div_eq_mul_inv, neg_mul, ← mul_neg, h₁, eq_div_iff h, add_mul,
      mul_assoc, div_mul_cancel₀ _ h]
    field_simp
    ring
  have ht : tor (-a) (1 - z * u) = tor a (1 - z * u)⁻¹ := by
    rw [← zpow_neg_one, tor_zpow a h, neg_one_zsmul]
  rw [he, ← mul_assoc, ← mul_assoc, x_add _ (rt_neg ha), ← sub_eq_add_neg,
    x_rep (rt_neg ha) hr (inv_ne_zero hu), neg_neg, h₁, h₂, ht, mul_assoc,
    x_add _ (rt_neg ha), h₃]



variable {K : Type} [Field K] {b : L} {z u : K}

theorem tor_rep (a : L) (_hz : z ≠ 0) (hb : Rt b) (hu : u ≠ 0) :
    tor a z * rep b u = rep b u * tor (EIC.refl b a) z := by
  apply op_ext
  · intro h
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tor_cart, rep_cart hb hu,
      map_sub, map_smul, tor_cart, cor, tor_cart]
  · intro c hc
    obtain ⟨s, _, hs⟩ := rep_rv (K := K) hb hc
    have hip : ip a (EIC.refl b c) = ip (EIC.refl b a) c := by
      rw [EIC.refl, EIC.refl, ip_sub_right, ip_sub_left, ip_smul_left, ip_smul_right,
        ip_comm b a, mul_comm (ip b c)]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tor_rv _ _ hc, map_smul, hs u hu,
      map_smul, tor_rv _ _ (rt_refl hb hc), hip, smul_comm]

end HRC
