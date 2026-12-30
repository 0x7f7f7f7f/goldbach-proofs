import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusTrialityCartesianPolar : (by
  classical
  exact
    ∀ (A C : Type) [CommRing A] [AddCommGroup C] [Module A C]
      (ι : A →ₗ[A] C) (tr : C →ₗ[A] A) (I : Ideal A) (J : Submodule A C),
      IsUnit (2 : A) → (∀ a, tr (ι a) = 3*a) →
      (∀ a ∈ I, ι a ∈ J) → (∀ x ∈ J, tr x ∈ I) →
      ∀ (a : A) (x : C),
        ((2*a - tr x ∈ I ∧ (2 : A) • x - ι a ∈ J) ↔ (a ∈ I ∧ x ∈ J))) := by
  classical
  intro A C _ _ _ ι tr I J h2 htri hI hJ a x
  constructor
  · rintro ⟨h1, h2J⟩
    have htr2 : tr ((2 : A) • x - ι a) ∈ I := hJ _ h2J
    rw [map_sub, map_smul, smul_eq_mul, htri a] at htr2
    have hcomb : (2 : A) • (2 * a - tr x) + (2 * tr x - 3 * a) ∈ I :=
      I.add_mem (I.smul_mem 2 h1) htr2
    have ha_eq : (2 : A) • (2 * a - tr x) + (2 * tr x - 3 * a) = a := by
      rw [smul_eq_mul]; ring
    have haI : a ∈ I := by rwa [ha_eq] at hcomb
    have hιaJ : ι a ∈ J := hI a haI
    have h2xJ : (2 : A) • x ∈ J := by
      have hadd := J.add_mem h2J hιaJ
      rwa [sub_add_cancel] at hadd
    obtain ⟨u, hu⟩ := h2
    have hxJ : x ∈ J := by
      have hsm := J.smul_mem (u⁻¹ : Aˣ).val h2xJ
      rw [smul_smul, ← hu, Units.inv_mul, one_smul] at hsm
      exact hsm
    exact ⟨haI, hxJ⟩
  · rintro ⟨haI, hxJ⟩
    refine ⟨?_, ?_⟩
    · have h2a : 2 * a ∈ I := by
        simpa [smul_eq_mul] using I.smul_mem 2 haI
      exact I.sub_mem h2a (hJ x hxJ)
    · exact J.sub_mem (J.smul_mem 2 hxJ) (hI a haI)
