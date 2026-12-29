import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent

/-! Integer-weight pairs. The second vector is obtained from the first by
rescaling its finitely many eigencomponents. Lagrange interpolation realizes
these finitely many scalings as a single polynomial in the endomorphism. -/

noncomputable section
open scoped TensorProduct
namespace PW

variable {k H V W : Type} [Field k] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

inductive Scaled (D : Module.End k V) (a : kˣ) : V → V → Prop
  | eigen (i : ℤ) (v : V) (h : D v = (i : k) • v) :
      Scaled D a v (((a ^ i : kˣ) : k) • v)
  | add {v u w t : V} : Scaled D a v u → Scaled D a w t → Scaled D a (v + w) (u + t)

namespace Scaled

variable {D : Module.End k V} {E : Module.End k W} {a : kˣ}
    {v u : V} {w t : W}

theorem zero : Scaled D a 0 0 := by
  simpa using (Scaled.eigen (D := D) (a := a) 0 0 (by simp))

theorem sum {ι : Type} (s : Finset ι) (f g : ι → V)
    (h : ∀ i, Scaled D a (f i) (g i)) :
    Scaled D a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (D := D) (a := a))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem map (h : Scaled D a v u) (f : V →ₗ[k] W) (hf : ∀ x, E (f x) = f (D x)) :
    Scaled E a (f v) (f u) := by
  induction h with
  | eigen i x hx =>
    rw [map_smul]
    exact eigen i _ (by rw [hf, hx, map_smul])
  | add _ _ ih ij =>
    rw [map_add, map_add]
    exact ih.add ij

theorem interpolate (h : Scaled D a v u) :
    ∃ s : Finset ℤ, ∀ p : Polynomial k, (∀ i ∈ s, p.eval (i : k) = ((a^i : kˣ) : k)) →
      Polynomial.aeval D p v = u := by
  induction h with
  | eigen i x hx =>
    refine ⟨{i}, fun p hp => ?_⟩
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul hx, hp i (Finset.mem_singleton_self i)]
  | add _ _ ih ij =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ij
    refine ⟨s ∪ t, fun p hp => ?_⟩
    rw [map_add, hs p (fun i hi => hp i (Finset.mem_union_left t hi)),
      ht p (fun i hi => hp i (Finset.mem_union_right s hi))]

theorem stable [CharZero k] (h : Scaled D a v u) (S : Submodule k V)
    (hs : ∀ x ∈ S, D x ∈ S) (hv : v ∈ S) : u ∈ S := by
  obtain ⟨s, he⟩ := h.interpolate
  let r := fun i : ℤ => ((a ^ i : kˣ) : k)
  let p := Lagrange.interpolate s (Int.cast : ℤ → k) r
  have hp : Polynomial.aeval D p v = u :=
    he p (fun _ hi => Lagrange.eval_interpolate_at_node r Int.cast_injective.injOn hi)
  rw [← hp]
  have hpw (m : ℕ) : (D ^ m) v ∈ S := by
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hs _ ih
  induction p using Polynomial.induction_on' with
  | monomial m c =>
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact S.smul_mem _ (hpw m)
  | add p q ih iq =>
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem ih iq

variable [FiniteDimensional k V] [FiniteDimensional k W]
    (X : UPEC.Tangent k H) (ρ : Representation k H V) (σ : Representation k H W)

theorem prod (hv : Scaled (X.act ρ) a v u) (hw : Scaled (X.act σ) a w t) :
    Scaled (X.act (ρ.prod σ)) a (v,w) (u,t) := by
  let f := LinearMap.inl k V W
  let g := LinearMap.inr k V W
  have hf := hv.map f (X.nat ρ (ρ.prod σ) f (by simp [f]))
  have hg := hw.map g (X.nat σ (ρ.prod σ) g (by simp [g]))
  simpa [f, g] using hf.add hg

theorem tprod (hv : Scaled (X.act ρ) a v u) (hw : Scaled (X.act σ) a w t) :
    Scaled (X.act (ρ.tprod σ)) a (v ⊗ₜ[k] w) (u ⊗ₜ[k] t) := by
  induction hv with
  | add _ _ ih ij =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
    exact ih.add ij
  | eigen i x hx =>
    induction hw with
    | add _ _ ih ij =>
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
      exact ih.add ij
    | eigen j y hy =>
      have he : X.act (ρ.tprod σ) (x ⊗ₜ[k] y) = ((i+j : ℤ) : k) • (x ⊗ₜ[k] y) := by
        have h := X.leib ρ σ (ρ.tprod σ) (TensorProduct.mk k V W)
          (fun _ _ _ => by simp) x y
        simpa [Int.cast_add, add_smul, hx, hy, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul] using h
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      simpa only [zpow_add, Units.val_mul, mul_smul]
        using (eigen (a := a) (i+j) _ he)

end Scaled
end PW
