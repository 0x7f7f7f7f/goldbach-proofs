import Mathlib

open TensorProduct

namespace OptDesc

private theorem choose_component {F R K : Type} [Field F] [CommRing R] [Algebra F R]
    [IsNoetherianRing R] [Field K] [Algebra F K] (ev : R →ₐ[F] K) :
    ∃ e : R, e * e = e ∧ ev e = 1 ∧ ∀ f : R, f * f = f → ev f = 1 → e * f = e := by
  let ann := fun e : R => LinearMap.ker (LinearMap.mul R R e)
  let s : Set (Submodule R R) := {I | ∃ e : R, e * e = e ∧ ev e = 1 ∧ I = ann e}
  have h : s.Nonempty := ⟨ann 1, 1, one_mul 1, map_one ev, rfl⟩
  obtain ⟨I, ⟨e, he, hv, rfl⟩, hi⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) s h
  refine ⟨e, he, hv, fun f hf hw => ?_⟩
  have hm : ann (e * f) ∈ s :=
    ⟨e * f, by rw [mul_mul_mul_comm, he, hf], by rw [map_mul, hv, hw, one_mul], rfl⟩
  have hle : ann e ≤ ann (e * f) := by
    intro x hx
    change e * x = 0 at hx
    change e * f * x = 0
    rw [mul_right_comm, hx, zero_mul]
  have hrev : ann (e * f) ≤ ann e := by
    by_contra hn
    exact hi _ hm (lt_of_le_not_ge hle hn)
  have hx : 1 - f ∈ ann (e * f) := by
    change e * f * (1 - f) = 0
    rw [mul_assoc, mul_sub, mul_one, hf, sub_self, mul_zero]
  have hy : e * (1 - f) = 0 := hrev hx
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hy

private theorem fixed_power {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (x : K) (h : ∀ σ : K ≃ₐ[F] K, σ x = x) :
    ∃ n : ℕ, x ^ (ringExpChar F) ^ n ∈ (algebraMap F K).range := by
  classical
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  apply (minpoly.natSepDegree_eq_one_iff_pow_mem (ringExpChar F)).mp
  rw [Polynomial.natSepDegree_eq_of_isAlgClosed K, Finset.card_eq_one]
  have hx := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  refine ⟨x, ?_⟩
  ext y
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots, Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨σ, hs⟩ := minpoly.exists_algEquiv_of_root' hx hy.2
    exact hs.symm.trans (h σ)
  · rintro rfl
    exact ⟨minpoly.ne_zero hx.isIntegral, minpoly.aeval _ _⟩

private theorem descend_component {F K C : Type} [Field F] [Field K] [Algebra F K]
    [IsAlgClosure F K] [CommRing C] [Algebra F C] [Nontrivial (K ⊗[F] C)]
    (e : K ⊗[F] C) (he : e * e = e)
    (h : ∀ σ : K ≃ₐ[F] K, Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[F] C) e = e) :
    ∃ d : C, (1 : K) ⊗ₜ[F] d = e := by
  classical
  let b := Module.Free.chooseBasis F C
  let q := ringExpChar F
  let : ExpChar (K ⊗[F] C) q :=
    expChar_of_injective_ringHom (algebraMap F (K ⊗[F] C)).injective q
  let : Algebra C (K ⊗[F] C) :=
    (Algebra.TensorProduct.includeRight : C →ₐ[F] K ⊗[F] C).toAlgebra
  have hmem : e ∈ Subalgebra.perfectClosure C (K ⊗[F] C) q := by
    rw [← (b.baseChange K).linearCombination_repr e, Finsupp.linearCombination_apply,
      Finsupp.sum]
    apply sum_mem
    intro i _
    have hfix : ∀ σ : K ≃ₐ[F] K, σ ((b.baseChange K).repr e i) = (b.baseChange K).repr e i := by
      intro σ
      let T := Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[F] C)
      have aux : ∀ x : K ⊗[F] C, σ ((b.baseChange K).repr x i) = (b.baseChange K).repr (T x) i := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul k c =>
          change σ ((b.baseChange K).repr (k ⊗ₜ[F] c) i) =
            (b.baseChange K).repr (σ k ⊗ₜ[F] c) i
          rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, map_smul]
        | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
      exact (aux e).trans (congrArg (fun x => (b.baseChange K).repr x i) (h σ))
    obtain ⟨n, a, ha⟩ := fixed_power _ hfix
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Subalgebra.mem_perfectClosure_iff]
    refine ⟨n, a • (b i ^ q ^ n), ?_⟩
    change (1 : K) ⊗ₜ[F] (a • (b i ^ q ^ n)) = _
    rw [Algebra.TensorProduct.tmul_pow, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [show algebraMap F K a = (b.baseChange K).repr e i ^ q ^ n from ha]
  obtain ⟨n, d, hd⟩ := Subalgebra.mem_perfectClosure_iff.mp hmem
  exact ⟨d, hd.trans (IsIdempotentElem.pow_eq he (pow_ne_zero n (expChar_pos F q).ne'))⟩

theorem component : ∀ (F K C : Type) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
 [CommRing C] [Algebra F C] [Algebra.FiniteType F C] (ε : C →ₐ[F] F),
 let R:=TensorProduct F K C
 let ev:R →ₐ[F] K:=Algebra.TensorProduct.lift (AlgHom.id F K)
   ((IsScalarTower.toAlgHom F F K).comp ε) (fun _ _ => Commute.all _ _)
 let base:C →ₐ[F] R:=Algebra.TensorProduct.includeRight
 ∃ d:C,d*d=d ∧ ε d=1 ∧ (∀ f:R,f*f=f → ev f=1 → base d*f=base d) := by
  intro F K C _ _ _ _ _ _ _ ε R ev base
  have : Nontrivial (K ⊗[F] C) := by
    refine ⟨0, 1, fun h => zero_ne_one (α := K) ?_⟩
    simpa using congrArg ev h
  have : IsNoetherianRing (K ⊗[F] C) :=
    Algebra.FiniteType.isNoetherianRing K (K ⊗[F] C)
  obtain ⟨e, he, hv, hi⟩ := choose_component ev
  have hfix : ∀ σ : K ≃ₐ[F] K, Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[F] C) e = e := by
    intro σ
    let T := Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[F] C)
    have hcomm : ∀ x : R, ev (T x) = σ (ev x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul k c =>
        change ev (σ k ⊗ₜ[F] c) = σ (ev (k ⊗ₜ[F] c))
        change σ k * algebraMap F K (ε c) = σ (k * algebraMap F K (ε c))
        rw [map_mul, σ.commutes]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    have h₁ := hi (T e) (by rw [← map_mul, he]) (by rw [hcomm, hv, map_one])
    have h₂ := hi (T.symm e) (by rw [← map_mul, he]) (by
      apply σ.injective
      rw [← hcomm, T.apply_symm_apply, hv, map_one])
    have h₃ := congrArg T h₂
    rw [map_mul, T.apply_symm_apply, mul_comm, h₁] at h₃
    exact h₃.symm
  obtain ⟨d, hd⟩ := descend_component e he hfix
  have hbd : base d = e := hd
  have hinj : Function.Injective base :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  refine ⟨d, hinj (by rw [map_mul, hbd, he]), ?_, by rw [hbd]; exact hi⟩
  apply (algebraMap F K).injective
  have hval := congrArg ev hbd
  change (1 : K) * algebraMap F K (ε d) = ev e at hval
  rwa [one_mul, hv, ← map_one (algebraMap F K)] at hval

end OptDesc
