import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Jacobi
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary

noncomputable section
open scoped Classical
namespace EIC

theorem jet_update {K : Type} [Field K] [CharP K 3] (g : Op K) (hunit : IsUnit g)
    (hg : ∀ u v : Space K, g (ad u v) = ad (g u) (g v))
    (a : L) (ha : Rt a) (c d t u : K) (X Q Z W : Space K)
    (hz : Z = c • rv K beta + ad X (xi K))
    (hw : (2 : K) • W = (2 * d) • rv K beta + ad Q (xi K) + ad X (c • rv K beta + Z)) :
    ∃ X' Q' Z' W' : Space K,
      g Z' = g Z + t • rootOp K a (g (xi K)) ∧
      g W' = g W + t • rootOp K a (g Z) + u • rootOp K a (g (xi K)) +
        t ^ 2 • quad K a (g (xi K)) ∧
      Z' = c • rv K beta + ad X' (xi K) ∧
      (2 : K) • W' = (2 * d) • rv K beta + ad Q' (xi K) + ad X' (c • rv K beta + Z') := by
  obtain ⟨hinj, hsurj⟩ := (Module.End.isUnit_iff g).mp hunit
  obtain ⟨x, hx⟩ := hsurj (t • rv K a)
  obtain ⟨y, hy⟩ := hsurj (u • rv K a)
  obtain ⟨V, hV⟩ := hsurj (t ^ 2 • quad K a (g (xi K)))
  have hx' (v : Space K) : g (ad x v) = t • rootOp K a (g v) := by
    rw [hg, hx, ad_smul, ad_rv K ha, LinearMap.smul_apply]
  have hy' (v : Space K) : g (ad y v) = u • rootOp K a (g v) := by
    rw [hg, hy, ad_smul, ad_rv K ha, LinearMap.smul_apply]
  have hV' : (2 : K) • V = ad x (ad x (xi K)) := by
    apply hinj
    have hsq := LinearMap.congr_fun (rootOp_sq K ha) (g (xi K))
    rw [mul_apply_eq_comp, LinearMap.smul_apply] at hsq
    rw [map_smul, hV, hx', hx', map_smul, ← mul_smul t t, ← pow_two, hsq]
    exact smul_comm _ _ _
  refine ⟨X + x, Q + (2 : K) • y + ad x X, Z + ad x (xi K),
    W + ad x Z + ad y (xi K) + V, ?_, ?_, ?_, ?_⟩
  · rw [map_add, hx']
  · rw [map_add, map_add, map_add, hx', hy', hV]
  · rw [hz, ad_add, LinearMap.add_apply, add_assoc]
  · rw [smul_add, smul_add, smul_add, hw, hV', ad_add, ad_add, ad_smul, ad_bracket,
      ad_add]
    simp only [LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, hz, map_add, two_smul K]
    abel

end EIC
