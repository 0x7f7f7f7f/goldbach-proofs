import Mathlib
-- Danus Langlands_function_fields_fact_graph, facts/180922597b446c2f.md L94, Highest vector spectator action. Source digest fa320b13cee618006094b3d381759ab1bc41e5dfc84508fee691b68c15881ad3. Related manuscript https://jihaoliu.org/abs/2612.0205v1/

theorem Conjectures.LanglandsBridges.DanusSpectatorHighestAction : (by
  classical
  exact
    ∀ (k H A B I : Type) [Field k] [CharZero k] [Fintype I]
      [AddCommGroup H] [Module k H] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (Ω : Module.End k (TensorProduct k H A)) (v : H) (w : A) (b : B)
      (X : I → Module.End k H) (Y : I → Module.End k A)
      (Z : I → Module.End k H) (W : I → Module.End k A) (d M : k),
      v ≠ 0 → w ≠ 0 → b ≠ 0 → 3*d ≠ 2*M →
      (∀ i, X i v = 0) → (∀ i, W i w = 0) →
      Ω (TensorProduct.tmul k v w) = d • TensorProduct.tmul k v w +
        ∑ i, (TensorProduct.tmul k (X i v) (Y i w) + TensorProduct.tmul k (Z i v) (W i w)) →
      let E := TensorProduct.map ((2*M) • (1 : Module.End k (TensorProduct k H A)) - 3 • Ω)
        (LinearMap.id : B →ₗ[k] B)
      E (TensorProduct.tmul k (TensorProduct.tmul k v w) b) ≠ 0) := by
  intro k H A B I _ _ _ _ _ _ _ _ _ Ω v w b X Y Z W d M hv hw hb hd hX hW hΩ
  have ht {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
      {u : U} {z : V} (hu : u ≠ 0) (hz : z ≠ 0) : TensorProduct.tmul k u z ≠ 0 := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hu
    intro he
    apply hz
    have hg := congrArg (TensorProduct.map f (LinearMap.id : V →ₗ[k] V)) he
    simpa [hf] using congrArg (TensorProduct.lid k V) hg
  simp [hX, hW] at hΩ
  dsimp only
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, hΩ]
  apply ht _ hb
  rw [← Nat.cast_smul_eq_nsmul k 3, Nat.cast_ofNat, smul_smul, ← sub_smul]
  exact smul_ne_zero (sub_ne_zero.mpr hd.symm) (ht hv hw)
