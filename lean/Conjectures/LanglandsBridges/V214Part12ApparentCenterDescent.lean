import Mathlib

theorem Conjectures.LanglandsBridges.V214Part12ApparentCenterDescent : (by
  classical
  exact
    ∀ (B C U : Type) [CommRing B] [CommRing C] [CommRing U]
      [Algebra ℂ B] [Algebra ℂ C] [Algebra ℂ U]
      [Algebra B U] [Algebra B C] [IsScalarTower ℂ B U] [IsScalarTower ℂ B C]
      (V P : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
      (ρ : B →ₐ[ℂ] Module.End ℂ V) (φ : U →ₐ[ℂ] Module.End ℂ P)
      (loc : V →ₗ[ℂ] P) (D : Subalgebra ℂ (Module.End ℂ P)),
      Function.Surjective (algebraMap B C) →
      (∀ b, algebraMap B C b = 0 ↔ ρ b = 0) →
      (∀ b v, φ (algebraMap B U b) (loc v) = loc (ρ b v)) →
      (∀ u, ∀ d ∈ D, Commute (φ u) d) →
      Submodule.span ℂ {p : P | ∃ d ∈ D, ∃ v, p = d (loc v)} = ⊤ →
      ∃! ψ : TensorProduct B U C →ₐ[ℂ] Module.End ℂ P,
        ∀ u, ψ (TensorProduct.tmul B u 1) = φ u) := by
  classical
  intro B C U _ _ _ _ _ _ _ _ _ _ V P _ _ _ _ ρ φ loc D hsur hker hloc hcom hspan
  have h0 : ∀ b, algebraMap B C b = 0 → φ (algebraMap B U b) = 0 := by
    intro b hb
    have hb' := (hker b).mp hb
    have h1 : Submodule.span ℂ {p : P | ∃ d ∈ D, ∃ v, p = d (loc v)} ≤ LinearMap.ker (φ (algebraMap B U b)) := by
      rw [Submodule.span_le]
      rintro _ ⟨d, hd, v, rfl⟩
      change φ (algebraMap B U b) (d (loc v)) = 0
      have h2 := LinearMap.congr_fun (hcom (algebraMap B U b) d hd).eq (loc v)
      change φ (algebraMap B U b) (d (loc v)) = d (φ (algebraMap B U b) (loc v)) at h2
      rw [h2, hloc, hb', LinearMap.zero_apply, map_zero, map_zero]
    rw [hspan] at h1
    ext p
    exact h1 (Submodule.mem_top (x := p))
  let N : Ideal U := RingHom.ker φ
  let φ' : U ⧸ N →+* Module.End ℂ P := Ideal.Quotient.lift N (φ : U →+* Module.End ℂ P) (fun a ha => ha)
  have hφ' : ∀ u, φ' (Ideal.Quotient.mk N u) = φ u := fun u => Ideal.Quotient.lift_mk N _ _
  let g : B →+* U ⧸ N := (Ideal.Quotient.mk N).comp (algebraMap B U)
  have hg : RingHom.ker (algebraMap B C) ≤ RingHom.ker g := by
    intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h0 b hb)
  let γ : C →+* U ⧸ N := RingHom.liftOfSurjective (algebraMap B C) hsur ⟨g, hg⟩
  have hγ : ∀ b, γ (algebraMap B C b) = g b := fun b =>
    RingHom.liftOfRightInverse_comp_apply (algebraMap B C) _ (Function.rightInverse_surjInv hsur) ⟨g, hg⟩ b
  let γ' : C →ₐ[B] U ⧸ N := { γ with commutes' := fun b => hγ b }
  let ψ0 : TensorProduct B U C →ₐ[B] U ⧸ N :=
    Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ B N) γ' (fun _ _ => Commute.all _ _)
  have hψ0 : ∀ u c, ψ0 (TensorProduct.tmul B u c) = Ideal.Quotient.mk N u * γ c := fun u c =>
    Algebra.TensorProduct.lift_tmul _ _ _ u c
  let ψ : TensorProduct B U C →ₐ[ℂ] Module.End ℂ P :=
    { φ'.comp (ψ0 : TensorProduct B U C →+* U ⧸ N) with
      commutes' := fun r => by
        change φ' (ψ0 (algebraMap ℂ (TensorProduct B U C) r)) = _
        rw [Algebra.TensorProduct.algebraMap_apply, hψ0, map_one, mul_one, hφ', AlgHom.commutes] }
  have hψ : ∀ u, ψ (TensorProduct.tmul B u 1) = φ u := by
    intro u
    change φ' (ψ0 (TensorProduct.tmul B u 1)) = _
    rw [hψ0, map_one, mul_one, hφ']
  refine ⟨ψ, hψ, fun χ hχ => ?_⟩
  ext t : 1
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul u c =>
    obtain ⟨b, rfl⟩ := hsur c
    have e : TensorProduct.tmul B u (algebraMap B C b) = TensorProduct.tmul B (b • u) (1 : C) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [e, hχ, hψ]
