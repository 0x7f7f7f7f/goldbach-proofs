import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common

noncomputable section
open scoped Classical
namespace ACG

private theorem eval_codimension {ι K : Type} [Field K] (i : ι)
    (U : Submodule K (ι → K)) [FiniteDimensional K U] {f : ι → K}
    (hf : f ∈ U) (hi : f i ≠ 0) :
    Module.finrank K ↥(U ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)) + 1 =
      Module.finrank K U := by
  let p : (ι → K) →ₗ[K] K := LinearMap.proj i
  have hp : p.comp U.subtype ≠ 0 := fun h =>
    hi (LinearMap.congr_fun h (⟨f, hf⟩ : U))
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hp
  rw [LinearMap.ker_comp] at hk
  have he := Submodule.comapSubtypeEquivOfLe (show U ⊓ p.ker ≤ U from inf_le_left)
  rw [← he.finrank_eq, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  exact hk

theorem filtered_le {ι K : Type} [Field K] (w : ι → ℕ) (U V : Submodule K (ι → K))
    [FiniteDimensional K U] [FiniteDimensional K V]
    (h : ∀ (f : ι → K), f ∈ U → ∀ d : ℕ, (∀ i, w i < d → f i = 0) →
      (fun i => if w i = d then f i else 0) ∈ V) :
    Module.finrank K U ≤ Module.finrank K V := by
  induction hn : Module.finrank K U using Nat.strong_induction_on generalizing U V with
  | ind n ih =>
    by_cases hu : U = ⊥
    · subst U
      simp at hn
      omega
    obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    have hex : ∃ d, ∃ i, w i = d ∧ f i ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨w i, i, rfl, hi⟩
    obtain ⟨i, hi, hfi⟩ := Nat.find_spec hex
    have hlow : ∀ j, w j < Nat.find hex → f j = 0 := fun j hj =>
      Classical.byContradiction fun hne' => Nat.find_min hex hj ⟨j, rfl, hne'⟩
    have hv := h f hf (Nat.find hex) hlow
    have hU := eval_codimension i U hf hfi
    have hV := eval_codimension i V hv (by simpa only [hi, ite_true] using hfi)
    let Z := LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
    have hlt : Module.finrank K ↥(U ⊓ Z) < n := by
      unfold Z
      omega
    have h' : Module.finrank K ↥(U ⊓ Z) ≤ Module.finrank K ↥(V ⊓ Z) := by
      refine ih _ hlt (U ⊓ Z) (V ⊓ Z) ?_ rfl
      intro g hg d hd
      refine ⟨h g hg.1 d hd, ?_⟩
      have hgi : g i = 0 := hg.2
      change (if w i = d then g i else 0) = 0
      simp [hgi]
    unfold Z at h'
    omega

end ACG
