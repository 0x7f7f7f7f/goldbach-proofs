import Mathlib

namespace TMSp

theorem multiple {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    {I : Type} (m : I → M) (b : I → R)
    {Ω : Type} (ev : Ω → R →+* ℂ) (hd : ∀ r : R, (∀ x : Ω, ev x r = 0) → r = 0)
    (p : R) (hp : ∀ t : M, p • t ∈ Submodule.span R (Set.range m)) :
      let solves : {F : Type} → [Field F] → (R →+* F) → (M → F) → Prop :=
        fun {_} [_] φ u =>
          (∀ s t : M, u (s + t) = u s + u t) ∧
          (∀ (r : R) (t : M), u (r • t) = φ r * u t) ∧
          (∀ i : I, u (m i) = φ (b i))
      (∀ x : Ω, ∃! u : M → ℂ, solves (ev x) u) →
      ∃ y : M →ₗ[R] R, (∀ i, y (m i) = p * b i) ∧
        ∀ (x : Ω) (u : M → ℂ), solves (ev x) u →
          ∀ t : M, ev x (y t) = ev x p * u t := by
  intro solves hs
  have liftSpan (t : M) (ht : t ∈ Submodule.span R (Set.range m)) :
      ∃ a : R, ∀ (x : Ω) (u : M → ℂ), solves (ev x) u → ev x a = u t := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      exact ⟨b i, fun _ _ hu => (hu.2.2 i).symm⟩
    | zero =>
      refine ⟨0, fun x u hu => ?_⟩
      simpa using (hu.2.1 0 (0 : M)).symm
    | add s t _ _ ihs iht =>
      obtain ⟨a, ha⟩ := ihs
      obtain ⟨c, hc⟩ := iht
      refine ⟨a + c, fun x u hu => ?_⟩
      rw [map_add, ha x u hu, hc x u hu, hu.1]
    | smul r t _ iht =>
      obtain ⟨a, ha⟩ := iht
      refine ⟨r * a, fun x u hu => ?_⟩
      rw [map_mul, ha x u hu, hu.2.1]
  choose y hy using fun t => liftSpan (p • t) (hp t)
  have evalY (x : Ω) (u : M → ℂ) (hu : solves (ev x) u) (t : M) :
      ev x (y t) = ev x p * u t := (hy t x u hu).trans (hu.2.1 p t)
  have extR (a c : R) (h : ∀ (x : Ω) (u : M → ℂ), solves (ev x) u →
      ev x a = ev x c) : a = c := by
    apply sub_eq_zero.mp
    apply hd
    intro x
    obtain ⟨u, hu, _⟩ := hs x
    rw [map_sub, h x u hu, sub_self]
  have hadd (s t : M) : y (s + t) = y s + y t := by
    apply extR
    intro x u hu
    rw [map_add, evalY x u hu, evalY x u hu, evalY x u hu, hu.1, mul_add]
  have hsmul (r : R) (t : M) : y (r • t) = r • y t := by
    apply extR
    intro x u hu
    rw [smul_eq_mul, map_mul, evalY x u hu, evalY x u hu, hu.2.1, mul_left_comm]
  refine ⟨{ toFun := y, map_add' := hadd, map_smul' := hsmul }, ?_, evalY⟩
  intro i
  change y (m i) = p * b i
  apply extR
  intro x u hu
  rw [evalY x u hu, hu.2.2, map_mul]

end TMSp
