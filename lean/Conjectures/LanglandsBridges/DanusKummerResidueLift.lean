import Mathlib

theorem Conjectures.LanglandsBridges.DanusKummerResidueLift : (by
  classical
  exact
    ∀ (k N H V C D : Type) [Field k] [CharZero k]
      [AddCommGroup N] [Module k N] [AddCommGroup H] [Module k H]
      [AddCommGroup V] [Module k V] [AddCommGroup C] [Module k C]
      [AddCommGroup D] [Module k D] [FiniteDimensional k V]
      (e : H →ₗ[k] V) (δ : V →ₗ[k] C) (a : C →ₗ[k] D)
      (w : N →ₗ[k] C) (g : Module.End k C) (b : C →ₗ[k] N),
      Function.Exact δ a → Function.Injective e → (∀ x, δ (e x) = 0) →
      (∀ n, g (w n) = w n) → (∀ n, a (g (w n)) = 0) →
      (∀ n, b (w n) = (14 : k) • n) →
      Function.Surjective (b.comp δ) ∧
      (∃ s : N →ₗ[k] V, ∀ n, b (δ (s n)) = n) ∧
      Module.finrank k H + Module.finrank k N ≤ Module.finrank k V) := by
  classical
  intro k N H V C D _ _ _ _ _ _ _ _ _ _ _ _ _ e δ a w g b hx he hz hg ha hb
  let f := b.comp δ
  have sur : Function.Surjective f := by
    intro n
    have eq : a (w n) = 0 := (congrArg a (hg n)).symm.trans (ha n)
    obtain ⟨v,hv⟩ := (hx (w n)).mp eq
    refine ⟨(14:k)⁻¹ • v,?_⟩
    change b (δ _) = n
    rw [map_smul,hv,map_smul,hb,inv_smul_smul₀ (by norm_num : (14:k) ≠ 0)]
  have top := LinearMap.range_eq_top.mpr sur
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective top
  refine ⟨sur,⟨s,fun n => LinearMap.congr_fun hs n⟩,?_⟩
  let j := e.codRestrict (LinearMap.ker f) (fun x => by
    rw [LinearMap.mem_ker]
    change b (δ (e x)) = 0
    rw [hz,map_zero])
  have h := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective j from fun _ _ h => he (congrArg Subtype.val h))
  have hdim := f.finrank_range_add_finrank_ker
  rw [top,finrank_top] at hdim
  omega
