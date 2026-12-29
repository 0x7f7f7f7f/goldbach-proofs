import Mathlib

namespace SimpleTraceIndependenceAux

theorem trace_indep_of_separating (K A I : Type) [Field K] [CharZero K] [Ring A] [Algebra K A]
    [Fintype I] (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, Module A (S i)] [∀ i, IsScalarTower K A (S i)]
    [∀ i, FiniteDimensional K (S i)] [∀ i, Nontrivial (S i)]
    (key : ∀ i, ∃ a : A, (∀ x : S i, a • x = x) ∧ ∀ j, j ≠ i → ∀ y : S j, a • y = 0) :
    LinearIndependent K (fun i => fun a : A =>
      LinearMap.trace K (S i) (Algebra.lsmul K K (S i) a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨a, ha1, ha0⟩ := key i
  have hev := congrFun hg a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  have hi : Algebra.lsmul K K (S i) a = LinearMap.id := by
    ext x
    simp [ha1 x]
  have hj : ∀ j, j ≠ i → Algebra.lsmul K K (S j) a = 0 := by
    intro j hji
    ext y
    simp [ha0 j hji y]
  rw [Finset.sum_eq_single i] at hev
  · rw [hi, LinearMap.trace_id] at hev
    have hpos : (Module.finrank K (S i) : K) ≠ 0 := by
      have h0 : 0 < Module.finrank K (S i) := Module.finrank_pos
      exact_mod_cast h0.ne'
    exact (mul_eq_zero.mp hev).resolve_right hpos
  · intro j _ hji
    rw [hj j hji, map_zero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

theorem separating_element (K A I : Type) [Field K] [Ring A] [Algebra K A] [Fintype I]
    (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, Module A (S i)] [∀ i, IsScalarTower K A (S i)]
    [∀ i, FiniteDimensional K (S i)] [∀ i, IsSimpleModule A (S i)]
    (hiso : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) (i : I) :
    ∃ a : A, (∀ x : S i, a • x = x) ∧ ∀ j, j ≠ i → ∀ y : S j, a • y = 0 := by
  classical
  have schur : ∀ (φ : Module.End A (∀ l, S l)) (l j : I), l ≠ j → ∀ x : S l,
      (φ (Pi.single l x)) j = 0 := by
    intro φ l j hlj x
    let ψ : S l →ₗ[A] S j := (LinearMap.proj j).comp (φ.comp (LinearMap.single A S l))
    rcases LinearMap.bijective_or_eq_zero ψ with hb | hz
    · exact absurd (hiso l j ⟨LinearEquiv.ofBijective ψ hb⟩) hlj
    · have hx := LinearMap.congr_fun hz x
      simpa [ψ] using hx
  have hdecomp : ∀ (φ : Module.End A (∀ l, S l)) (m : ∀ l, S l),
      (φ m) i = (φ (Pi.single i (m i))) i := by
    intro φ m
    conv_lhs => rw [← Finset.univ_sum_single m]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · intro l _ hli
      exact schur φ l i hli (m l)
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  let f : Module.End (Module.End A (∀ l, S l)) (∀ l, S l) :=
    { toFun := fun m => Pi.single i (m i)
      map_add' := by
        intro m n
        simp [Pi.single_add]
      map_smul' := by
        intro φ m
        show Pi.single i ((φ m) i) = φ (Pi.single i (m i))
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same]
          exact hdecomp φ m
        · rw [Pi.single_eq_of_ne hj]
          exact (schur φ i j (Ne.symm hj) (m i)).symm }
  haveI : Module.Finite (Module.End A (∀ l, S l)) (∀ l, S l) :=
    Module.Finite.of_restrictScalars_finite K _ _
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := ∀ l, S l) f
  refine ⟨r, ?_, ?_⟩
  · intro x
    have h1 := LinearMap.congr_fun hr (Pi.single i x)
    have h2 := congrFun h1 i
    simpa [f] using h2
  · intro j hji y
    have h1 := LinearMap.congr_fun hr (Pi.single j y)
    have h2 := congrFun h1 j
    simpa [f, Pi.single_eq_of_ne (Ne.symm hji)] using h2

end SimpleTraceIndependenceAux

theorem Conjectures.Liuxiv.SimpleTraceIndependence : (∀ (K A I : Type) [Field K] [CharZero K] [Ring A] [Algebra K A] [Fintype I]
  (S : I → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ i, Module A (S i)] [∀ i, IsScalarTower K A (S i)]
  [∀ i, FiniteDimensional K (S i)] [∀ i, IsSimpleModule A (S i)],
  (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) →
  LinearIndependent K (fun i => fun a : A =>
    LinearMap.trace K (S i) (Algebra.lsmul K K (S i) a))) := by
  intro K A I _ _ _ _ _ S _ _ _ _ _ _ hiso
  have hnt : ∀ i, Nontrivial (S i) := fun i => IsSimpleModule.nontrivial A (S i)
  have key : ∀ i, ∃ a : A, (∀ x : S i, a • x = x) ∧ ∀ j, j ≠ i → ∀ y : S j, a • y = 0 :=
    SimpleTraceIndependenceAux.separating_element K A I S hiso
  exact SimpleTraceIndependenceAux.trace_indep_of_separating K A I S key
