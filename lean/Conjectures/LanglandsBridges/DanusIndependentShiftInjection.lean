import Mathlib

theorem Conjectures.LanglandsBridges.DanusIndependentShiftInjection : (by
  classical
  exact
    ∀ (W V X A I : Type) [AddCommGroup W] [Module ℂ W]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [Fintype I]
      (φ : W →ₗ[ℂ] V) (E : W →ₗ[ℂ] X) (C : X →ₗ[ℂ] V)
      (D : Submodule ℂ V) (T : A → Module.End ℂ V)
      (μ : A → ℂ) (χ : I → A → ℂ),
      let P := fun (i : I) (a : A) (v : V) => T a v - χ i a • v
      (∀ w, φ w ∈ D → w = 0) →
      (∀ a w, T a (φ w) = μ a • φ w) →
      (∀ i, ∃ a, μ a ≠ χ i a) →
      (∀ (a : I → A) (l : List I), l.toFinset = Finset.univ → l.Nodup →
        ∀ w, l.foldl (fun v i => P i (a i) v) (C (E w) - φ w) ∈ D) →
      Function.Injective E) := by
  classical
  intro W V X A I _ _ _ _ _ _ _ φ E C D T μ χ P hd ht ha hm
  choose a he using ha
  have aux (l : List I) (w : W) (b : ℂ) (hb : b ≠ 0) :
      ∃ c : ℂ, c ≠ 0 ∧ l.foldl (fun v i => P i (a i) v) (b • φ w) = c • φ w := by
    induction l generalizing b with
    | nil => exact ⟨b,hb,rfl⟩
    | cons i l ih =>
      rw [List.foldl_cons]
      have eq : P i (a i) (b • φ w) = (b * (μ (a i) - χ i (a i))) • φ w := by
        simp only [P,map_smul,ht,smul_smul,mul_sub,sub_smul]
        rw [mul_comm (χ i (a i)) b]
      rw [eq]
      exact ih _ (mul_ne_zero hb (sub_ne_zero.mpr (he i)))
  apply (injective_iff_map_eq_zero E).mpr
  intro w hw
  have hh := hm a Finset.univ.toList (by simp) (Finset.nodup_toList _) w
  rw [hw,map_zero,zero_sub,← neg_one_smul ℂ] at hh
  obtain ⟨c,hc,h⟩ := aux Finset.univ.toList w (-1) (by norm_num)
  rw [h] at hh
  apply hd w
  simpa [smul_smul,hc] using D.smul_mem c⁻¹ hh
