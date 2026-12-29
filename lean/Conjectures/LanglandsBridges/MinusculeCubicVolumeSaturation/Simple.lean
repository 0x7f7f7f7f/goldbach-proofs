import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.SimpleMatrix

noncomputable section
open scoped Classical Matrix
namespace MCV
namespace Geo

variable {K : Type} [Field K] {G : Subgroup (AutV K)}

def root (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (z : K) : AutV K :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' (1 + z • op K wt i s))
    (Matrix.toLin' (1 + (-z) • op K wt i s))
    (by
      apply LinearMap.ext
      intro v
      rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        rootMat_inverse i hs, Matrix.one_mulVec, LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro v
      rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        rootMat_mul i hs, neg_add_cancel, zero_smul, add_zero, Matrix.one_mulVec,
        LinearMap.id_apply])

def Simple (G : Subgroup (AutV K)) : Prop :=
  ∀ i s hs (z : K), root i s hs z ∈ G

theorem root_apply (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (z : K) (v : V K) :
    root i s hs z v = (1 + z • op K wt i s) *ᵥ v := rfl

theorem root_e (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (z : K) (t : I) :
    root i s hs z (e K t) = e K t + z • (if wt t i = -s then e K (refl i t) else 0) := by
  rw [root_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, op_e K i hs]

theorem root_zero (K : Type) [Field K] (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    root i s hs (0 : K) = 1 := by
  apply LinearEquiv.ext
  intro v
  rw [root_apply, zero_smul, add_zero, Matrix.one_mulVec]
  rfl

theorem root_mul (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (z u : K) :
    root i s hs z * root i s hs u = root i s hs (z + u) := by
  apply LinearEquiv.ext
  intro v
  rw [mul_apply_eq_comp, root_apply, root_apply, Matrix.mulVec_mulVec,
    rootMat_mul i hs, root_apply]

theorem root_inv (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (z : K) :
    (root i s hs z)⁻¹ = root i s hs (-z) := by
  apply LinearEquiv.ext
  intro v
  rfl

theorem root_det (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (z : K) :
    LinearEquiv.det (root i s hs z) = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (Matrix.toLin' (1 + z • op K wt i s)) = 1
  rw [LinearMap.det_toLin', rootMat_det i hs]

def weyl (i : J) (z : K) : AutV K :=
  root i 1 (Or.inl rfl) z * root i (-1) (Or.inr rfl) (-z⁻¹) * root i 1 (Or.inl rfl) z

theorem weyl_mem (h : Simple G) (i : J) (z : K) : weyl i z ∈ G :=
  G.mul_mem (G.mul_mem (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _)

theorem weyl_det (i : J) (z : K) : LinearEquiv.det (weyl i z) = 1 := by
  simp only [weyl, map_mul, root_det, mul_one]

theorem weyl_e (i : J) {z : K} (hz : z ≠ 0) (t : I) :
    weyl i z (e K t) =
      (if wt t i = 1 then -z⁻¹ else if wt t i = -1 then z else 1) • e K (refl i t) := by
  rcases wt_cases t i with ht | ht | ht
  · simp [weyl, root_e, refl_wt_self, refl_invol, ht, smul_add, smul_smul, inv_mul_cancel₀ hz]
  · simp [weyl, root_e, refl_wt_self, refl_invol, ht, smul_add, smul_smul, mul_inv_cancel₀ hz]
  · simp [weyl, root_e, ht, refl_fixed i t ht]

theorem weyl_single (i : J) {z : K} (hz : z ≠ 0) (t : I) :
    weyl i z (Pi.single t 1) =
      (if wt t i = 1 then -z⁻¹ else if wt t i = -1 then z else 1) • Pi.single (refl i t) 1 :=
  weyl_e i hz t

end Geo
end MCV
