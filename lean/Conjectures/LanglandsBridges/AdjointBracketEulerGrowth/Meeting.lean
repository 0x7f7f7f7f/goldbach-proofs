import Mathlib

/- Two coordinate families with injective substitutions have a common
   value. The tensor product supplies a point over a nonzero algebra.
   Nullstellensatz specializes the finitely many coordinates. -/
noncomputable section
open scoped Classical TensorProduct
open MvPolynomial
namespace ABEG.Geometry

variable {K ι : Type} [Field K]

private theorem glue {A F G : Type} [CommRing A] [Field F] [Field G]
    [Algebra K A] [Algebra K F] [Algebra K G]
    (f : A →ₐ[K] F) (g : A →ₐ[K] G)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (D : Type) (_ : CommRing D) (_ : Nontrivial D) (_ : Algebra K D)
      (l : F →ₐ[K] D) (r : G →ₐ[K] D), ∀ a, l (f a) = r (g a) := by
  let _ := f.toRingHom.toAlgebra
  let _ := g.toRingHom.toAlgebra
  let _ : IsScalarTower K A F := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let _ : IsScalarTower K A G := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let D := F ⊗[A] G
  let _ : Nontrivial D :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A F G hf hg
  let _ : IsScalarTower K A D := inferInstance
  let l : F →ₐ[A] D := Algebra.TensorProduct.includeLeft
  let r : G →ₐ[A] D := Algebra.TensorProduct.includeRight
  refine ⟨D, inferInstance, inferInstance, inferInstance, l.restrictScalars K,
    r.restrictScalars K, fun a => ?_⟩
  exact (l.commutes a).trans (r.commutes a).symm

private theorem specialize [Finite ι] [IsAlgClosed K] {D : Type} [CommRing D]
    [Algebra K D] [Nontrivial D] (ψ : MvPolynomial ι K →ₐ[K] D) :
    ∃ t : ι → K, ∀ p : MvPolynomial ι K, ψ p = 0 → aeval t p = 0 := by
  have h : RingHom.ker ψ ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial ι K) ∈ RingHom.ker ψ := h.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one ψ).symm.trans (RingHom.mem_ker.mp h1))
  obtain ⟨I,hI,h'⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨t,ht⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hI
  refine ⟨t,fun p hp => (mem_vanishingIdeal_singleton_iff _ _).mp ?_⟩
  rw [← ht]
  exact h' (RingHom.mem_ker.mpr hp)


private theorem evaluate {D : Type} [CommRing D] [Algebra K D]
    {σ : Type} (ψ : MvPolynomial σ K →ₐ[K] D) (u : ι → σ) (p : MvPolynomial ι K) :
    ψ (rename u p) = aeval (fun i => ψ (X (u i))) p := by
  have h : ψ.comp (rename u) = aeval (fun i => ψ (X (u i))) := by ext i; simp
  exact DFunLike.congr_fun h p

theorem meet [Finite ι] [IsAlgClosed K]
    {f g : ι → MvPolynomial ι K}
    (hf : Function.Injective (aeval (R := K) f))
    (hg : Function.Injective (aeval (R := K) g))
    {p : MvPolynomial ι K} (hp : p ≠ 0) :
    ∃ s t : ι → K, eval s p ≠ 0 ∧ ∀ i, eval s (f i) = eval t (g i) := by
  let M := MvPolynomial ι K
  let F := FractionRing M
  let j : M →ₐ[K] F := IsScalarTower.toAlgHom K M F
  have hj : Function.Injective j := IsFractionRing.injective M F
  obtain ⟨D, _, _, _, l, r, h⟩ :=
    glue (j.comp (aeval f)) (j.comp (aeval g)) (hj.comp hf) (hj.comp hg)
  let σ := Option (ι ⊕ ι)
  let a : ι → σ := fun i => some (.inl i)
  let b : ι → σ := fun i => some (.inr i)
  let y : σ → D := fun o => match o with
    | none => l ((j p)⁻¹)
    | some (.inl i) => l (j (X i))
    | some (.inr i) => r (j (X i))
  let ψ : MvPolynomial σ K →ₐ[K] D := aeval y
  have ha (q : M) : ψ (rename a q) = l (j q) := by
    have e : ψ.comp (rename a) = l.comp j := by
      ext i
      simp only [AlgHom.comp_apply,rename_X,ψ,aeval_X]
      rfl
    exact DFunLike.congr_fun e q
  have hb (q : M) : ψ (rename b q) = r (j q) := by
    have e : ψ.comp (rename b) = r.comp j := by
      ext i
      simp only [AlgHom.comp_apply,rename_X,ψ,aeval_X]
      rfl
    exact DFunLike.congr_fun e q
  obtain ⟨u,hu⟩ := specialize ψ
  refine ⟨u ∘ a,u ∘ b,?_,?_⟩
  · have e : ψ (rename a p * X none - 1) = 0 := by
      have hn : j p ≠ 0 := fun he => hp (hj (he.trans (map_zero j).symm))
      rw [map_sub,map_one,map_mul,ha, show ψ (X none) = y none from aeval_X y none]
      change l (j p) * l ((j p)⁻¹) - 1 = 0
      rw [← map_mul,mul_inv_cancel₀ hn,map_one,sub_self]
    have H := hu _ e
    rw [map_sub,map_one,map_mul,evaluate,aeval_X] at H
    simp only [aeval_X,aeval_eq_eval] at H
    intro hz
    exact zero_ne_one ((zero_mul _).symm.trans
      ((congrArg (fun z => z * u none) hz).symm.trans (sub_eq_zero.mp H)))
  · intro i
    have e : ψ (rename a (f i) - rename b (g i)) = 0 := by
      rw [map_sub,ha,hb]
      have hi := h (X i)
      simp only [AlgHom.comp_apply,aeval_X] at hi
      exact sub_eq_zero.mpr hi
    have H := hu _ e
    rw [map_sub,evaluate,evaluate] at H
    simp only [aeval_X,aeval_eq_eval] at H
    exact sub_eq_zero.mp H

end ABEG.Geometry
