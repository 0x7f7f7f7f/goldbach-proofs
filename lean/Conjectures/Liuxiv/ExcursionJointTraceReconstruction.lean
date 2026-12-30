import Mathlib
import Conjectures.Liuxiv.PseudocharTraceUnique

private theorem short_words {I V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : List I → V) (T : I → V →ₗ[ℂ] V)
    (ht : ∀ i w, f (i :: w) = T i (f w)) (L : V →ₗ[ℂ] ℂ)
    (h : ∀ w : List I, w.length < Module.finrank ℂ V → L (f w) = 0) :
    ∀ w, L (f w) = 0 := by
  let D := Module.finrank ℂ V
  let U (k : ℕ) := Submodule.span ℂ (f '' {w : List I | w.length < k})
  have mono : Monotone U := by
    intro k l hkl
    exact Submodule.span_mono (Set.image_mono (fun _ hw => lt_of_lt_of_le hw hkl))
  have ex : ∃ k ≤ D, U (k+1) = U k := by
    by_contra! hn
    have inc (k : ℕ) (hk : k ≤ D + 1) : k ≤ Module.finrank ℂ (U k) := by
      induction k with
      | zero => omega
      | succ k ih =>
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (mono (Nat.le_succ k)) (Ne.symm (hn k (by omega)))))
    exact (Nat.not_succ_le_self D) ((inc (D+1) le_rfl).trans (U _).finrank_le)
  obtain ⟨k, hk, he⟩ := ex
  have sub : U k ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact h w (lt_of_lt_of_le hw hk)
  intro w
  apply sub
  induction w with
  | nil => rw [← he]; exact Submodule.subset_span ⟨[], Nat.zero_lt_succ _, rfl⟩
  | cons i w ih =>
    rw [ht, ← he]
    suffices hu : U k ≤ (U (k+1)).comap (T i) from hu ih
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨i::a, Nat.succ_lt_succ ha, ht i a⟩



theorem Conjectures.Liuxiv.ExcursionJointTraceReconstruction : (∀ (G I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
    (s : I → G) (n : ℕ) (ρ σ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
  let word := fun w : List (I × Bool) =>
    (w.map fun a => if a.2 then s a.1 else (s a.1)⁻¹).prod
  let rep := fun τ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ =>
    (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp τ)
  Dense (Set.range word) →
  Continuous (fun g => (ρ g).val) → Continuous (fun g => (σ g).val) →
  Representation.IsSemisimpleRepresentation (k := ℂ) (rep ρ) →
  Representation.IsSemisimpleRepresentation (k := ℂ) (rep σ) →
  ((∀ w : List (I × Bool), w.length < 2 * n ^ 2 →
     Matrix.trace (ρ (word w)).val = Matrix.trace (σ (word w)).val) ↔
    ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ g, P * ρ g * P⁻¹ = σ g)) := by
  classical
  intro G I _ _ _ _ s n ρ σ word rep hd hc hc' hr hs
  constructor
  · intro h
    apply Conjectures.Liuxiv.PseudocharTraceUnique ℂ G n ρ σ hr hs
    let M := Matrix (Fin n) (Fin n) ℂ
    let f := fun w => ((ρ (word w)).val, (σ (word w)).val)
    let T : I × Bool → (M × M) →ₗ[ℂ] M × M := fun i => LinearMap.mul ℂ _ (f [i])
    let L : (M × M) →ₗ[ℂ] ℂ := (Matrix.traceLinearMap _ ℂ ℂ).comp
      (LinearMap.fst ℂ M M - LinearMap.snd ℂ M M)
    have ev (w) : L (f w) = 0 ↔ Matrix.trace (ρ (word w)).val = Matrix.trace (σ (word w)).val := by
      change Matrix.trace ((ρ (word w)).val - (σ (word w)).val) = 0 ↔ _
      rw [Matrix.trace_sub, sub_eq_zero]
    have hT : ∀ i w, f (i :: w) = T i (f w) := by
      intro i w
      change f (i :: w) = f [i] * f w
      have he : word (i :: w) = word [i] * word w := by simp only [word, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
      unfold f
      rw [he, map_mul, map_mul]
      rfl
    have hall := short_words f T hT L (by
      intro w hw
      apply (ev w).2
      apply h w
      simpa [M, Module.finrank_prod, Module.finrank_matrix, pow_two, two_mul] using hw)
    have dr : DenseRange word := hd
    have he := dr.equalizer (g := fun a => Matrix.trace (ρ a).val)
      (h := fun a => Matrix.trace (σ a).val)
      (by unfold Matrix.trace; fun_prop) (by unfold Matrix.trace; fun_prop)
      (funext fun w => (ev w).1 (hall w))
    exact fun a => congrFun he a
  · rintro ⟨P, hP⟩ w _
    rw [← hP, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
