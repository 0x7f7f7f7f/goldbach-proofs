import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubicLeafCoevaluation : (by
  classical
  exact
    ∀ (k V T W I J : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup T] [Module k T] [AddCommGroup W] [Module k W]
      [Fintype I] [Fintype J] (e : Module.Basis I k V) (d : Module.Basis J k V)
      (F : (V →ₗ[k] k) →ₗ[k] T) (b : V →ₗ[k] V →ₗ[k] W) (v : V),
      (∑ i, TensorProduct.tmul k (F (e.coord i)) (b (e i) v)) =
        ∑ j, TensorProduct.tmul k (F (d.coord j)) (b (d j) v)) := by
  classical
  intro k V T W I J _ _ _ _ _ _ _ _ _ e d F b v
  have hc (j : J) : d.coord j = ∑ i, d.repr (e i) j • e.coord i := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
    exact (d.sum_repr_mul_repr e x j).symm
  have he (i : I) : b (e i) v = ∑ j, d.repr (e i) j • b (d j) v := by
    conv_lhs => rw [← d.sum_repr (e i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [he, hc, map_sum, map_smul, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul]
  exact Finset.sum_comm
