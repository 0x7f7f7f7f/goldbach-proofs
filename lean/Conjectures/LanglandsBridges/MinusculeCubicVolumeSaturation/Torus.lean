import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Diagonal
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Simple

noncomputable section
open scoped Classical
namespace MCV
namespace Geo

variable {K : Type} [Field K] {G : Subgroup (AutV K)}

theorem Simple.torus (h : Simple G) : Torus G := by
  intro i z hz
  refine ⟨(weyl i z)⁻¹ * weyl i 1, G.mul_mem (G.inv_mem (weyl_mem h i z)) (weyl_mem h i 1), ?_⟩
  intro r
  rw [mul_apply_eq_comp]
  apply (weyl i z).symm_apply_eq.mpr
  rw [map_smul, weyl_e i hz, weyl_e i (one_ne_zero : (1 : K) ≠ 0), smul_smul]
  rcases wt_cases r i with hw | hw | hw <;> simp [hw, hz]

end Geo
end MCV
