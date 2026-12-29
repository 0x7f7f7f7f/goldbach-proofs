import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Normalizer
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Lower
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Bruhat

noncomputable section
open scoped Classical
namespace EIC
variable {K : Type} [Field K] [CharP K 3]

-- The simple negative coefficients detect the chamber of the middle factor.
theorem split_cut (κ : I → ℕ) (g : Op K)
    (hg : ∃ b ∈ lower (x (K:=K)), ∃ m ∈ normalizer (x (K:=K)),
      ∃ c ∈ lower (x (K:=K)), g = b * m * c) (h0 : cut κ 0 (g (xi K)))
    (d : ℤ) (hd : 0 ≤ d) (v : Space K) (hv : cut κ d (g v)) : cut κ d v := by
  obtain ⟨b, hb, m, hm, c, hc, rfl⟩ := hg
  rw [mul_apply_eq_comp, mul_apply_eq_comp, lower_cut κ 0 le_rfl b hb] at h0
  rw [mul_apply_eq_comp, mul_apply_eq_comp, lower_cut κ d hd b hb] at hv
  obtain ⟨l, hl⟩ := normalizer_coordinates m hm
  have hpos (i : I) : 0 ≤ wt κ (weyl l (e i)) := by
    obtain ⟨t, ht, ht'⟩ := hl _ (rt_neg (rt_e i))
    by_contra! h
    have hw : 0 < wt κ (weyl l (-e i)) := by rw [weyl_neg, wt_neg]; omega
    have he := h0 _ (weyl_rt l (rt_neg (rt_e i))) hw
    rw [ht', lower_simple c hc i, mul_one] at he
    exact ht he
  apply (lower_cut κ d hd c hc v).mp
  intro a ha hw
  obtain ⟨t, ht, ht'⟩ := hl a ha
  have he := hv _ (weyl_rt l ha) (by rwa [weyl_chamber κ l hpos a])
  rw [ht'] at he
  exact (mul_eq_zero.mp he).resolve_left ht

end EIC
