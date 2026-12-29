import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Torus
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Weyl

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [Field K] [CharP K 3] {b : L} {z u : K}

theorem tor_rep (a : L) (_hz : z ≠ 0) (hb : Rt b) (hu : u ≠ 0) :
    tor a z * rep b u = rep b u * tor (ERL.refl b a) z := by
  apply op_ext
  · intro h
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tor_cart, rep_cart hb hu,
      map_sub, map_smul, tor_cart, cor, tor_cart]
  · intro c hc
    obtain ⟨s, _, hs⟩ := rep_rv (K := K) hb hc
    have hip : ip a (ERL.refl b c) = ip (ERL.refl b a) c := by
      rw [ERL.refl, ERL.refl, ip_sub_right, ip_sub_left, ip_smul_left, ip_smul_right,
        ip_comm b a, mul_comm (ip b c)]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tor_rv _ _ hc, map_smul, hs u hu,
      map_smul, tor_rv _ _ (rt_refl hb hc), hip, smul_comm]

end ERL
