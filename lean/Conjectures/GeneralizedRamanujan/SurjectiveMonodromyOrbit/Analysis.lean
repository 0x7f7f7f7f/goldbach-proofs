import Mathlib
open scoped Topology
open Filter NormedSpace

theorem smoNeighborhood {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Module.Finite ℂ A]
    (S : Submodule ℂ A) (π : A →ₗ[ℂ] S) (hπ : ∀ s : S, π s.val = s)
    (Y : S →ₗ[ℂ] A) (x : S) (hs : Function.Surjective (fun y => π (Y y * x.val - x.val * Y y)))
    (R : S → Prop)
    (hr : ∀ y : S, R (π (exp (Y y) * x.val * exp (-(Y y))))) : ∀ᶠ z in 𝓝 x, R z := by
  letI : CompleteSpace A := FiniteDimensional.complete ℂ A
  letI : CompleteSpace S := FiniteDimensional.complete ℂ S
  let T := Y.toContinuousLinearMap
  let P := π.toContinuousLinearMap
  have hex : HasStrictFDerivAt exp (1 : A →L[ℂ] A) 0 := hasStrictFDerivAt_exp_zero
  have ha := (show HasStrictFDerivAt exp (1 : A →L[ℂ] A) (T 0) by simpa using hex).comp
    (0 : S) T.hasStrictFDerivAt
  have hb := (show HasStrictFDerivAt exp (1 : A →L[ℂ] A) (-T 0) by simpa using hex).comp
    (0 : S) T.hasStrictFDerivAt.neg
  have hc := P.hasStrictFDerivAt.comp (0 : S) ((ha.mul_const' x.val).mul' hb)
  have ht := hc.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    intro t
    obtain ⟨y,hy⟩ := hs t
    refine ⟨y,?_⟩
    simp [Function.comp_def, T, P, sub_eq_add_neg, add_comm] at hy ⊢
    exact hy)
  have he : ∀ᶠ t in Filter.map (fun y : S => π (exp (Y y) * x.val * exp (-(Y y)))) (𝓝 0), R t :=
    Filter.eventually_map.mpr (Filter.Eventually.of_forall hr)
  change Filter.map (fun y : S => π (exp (Y y) * x.val * exp (-(Y y)))) (𝓝 0) = 𝓝 (π (exp (Y 0) * x.val * exp (-(Y 0)))) at ht
  rw [ht] at he
  simpa [hπ] using he
