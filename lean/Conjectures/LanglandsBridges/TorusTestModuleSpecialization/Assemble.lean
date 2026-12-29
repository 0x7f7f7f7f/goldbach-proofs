import Mathlib

namespace TMSp

theorem assemble {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    {I : Type} (m : I → M) (b : I → R)
    {Ω : Type} (ev : Ω → R →+* ℂ) (hne : Nonempty Ω)
    (hd : ∀ r : R, (∀ x : Ω, ev x r = 0) → r = 0)
    (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] :
      let solves : {F : Type} → [Field F] → (R →+* F) → (M → F) → Prop :=
        fun {_} [_] φ u =>
          (∀ s t : M, u (s + t) = u s + u t) ∧
          (∀ (r : R) (t : M), u (r • t) = φ r * u t) ∧
          (∀ i : I, u (m i) = φ (b i))
      (∀ x : Ω, ∃! u : M → ℂ, solves (ev x) u) →
      (∀ x₀ : Ω, ∃ (p : R) (y : M →ₗ[R] R),
        ev x₀ p ≠ 0 ∧ (∀ t : M, p • t ∈ Submodule.span R (Set.range m)) ∧
        (∀ i, y (m i) = p * b i) ∧
        ∀ (x : Ω) (u : M → ℂ), solves (ev x) u →
          ∀ t : M, ev x (y t) = ev x p * u t) →
      ∃ f : M →ₗ[R] L,
        (∀ g : M → L, (solves (algebraMap R L) g ↔ g = ⇑f)) ∧
        ∀ x₀ : Ω, ∃ (p : R) (y : M →ₗ[R] R),
          p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
          (∀ t : M, algebraMap R L (y t) = algebraMap R L p * f t) ∧
          ∀ (x : Ω) (u : M → ℂ), solves (ev x) u →
            ∀ t : M, ev x (y t) = ev x p * u t := by
  intro solves hsol H
  obtain ⟨x⟩ := hne
  obtain ⟨p,y,hp,hs,hb,hy⟩ := H x
  have hp' : p ≠ 0 := fun e => hp (by rw [e,map_zero])
  let a := algebraMap R L
  have ha : Function.Injective a := IsFractionRing.injective R L
  have hpa : a p ≠ 0 := (map_ne_zero_iff a ha).mpr hp'
  let f : M →ₗ[R] L := (a p)⁻¹ • ((Algebra.linearMap R L).comp y)
  have eq (t : M) : a (y t) = a p * f t := (mul_inv_cancel_left₀ hpa _).symm
  have sat : solves a f := by
    refine ⟨map_add f, fun r t => ?_, fun i => ?_⟩
    · exact (map_smul f r t).trans (Algebra.smul_def r (f t))
    · apply mul_left_cancel₀ hpa
      rw [← eq, hb, map_mul]
  refine ⟨f,fun g => ⟨fun hg => ?_, by rintro rfl; exact sat⟩, fun x₀ => ?_⟩
  · have agree (u : M) (hu : u ∈ Submodule.span R (Set.range m)) : g u = f u := by
      induction hu using Submodule.span_induction with
      | mem z h =>
        obtain ⟨i,rfl⟩ := h
        exact (hg.2.2 i).trans (sat.2.2 i).symm
      | zero =>
        have hh := hg.1 0 0
        rw [zero_add] at hh
        rw [map_zero]
        exact (add_left_cancel (hh.symm.trans (add_zero _).symm))
      | add t u _ _ et eu =>
        rw [hg.1, map_add, et, eu]
      | smul r t _ et =>
        rw [hg.2.1,sat.2.1,et]
    funext t
    apply mul_left_cancel₀ hpa
    exact (hg.2.1 p t).symm.trans ((agree _ (hs t)).trans (sat.2.1 p t))
  · obtain ⟨q,z,hq,-,-,hz⟩ := H x₀
    refine ⟨q,z,fun e => hq (by rw [e,map_zero]),hq,fun t => ?_,hz⟩
    have h : p * z t = q * y t := by
      apply sub_eq_zero.mp
      apply hd
      intro i
      obtain ⟨u,hu,-⟩ := hsol i
      rw [map_sub, map_mul, map_mul, hz i u hu, hy i u hu]
      ring
    apply mul_left_cancel₀ hpa
    change a p * a (z t) = a p * (a q * f t)
    rw [← map_mul,h,map_mul,eq]
    ring

end TMSp
