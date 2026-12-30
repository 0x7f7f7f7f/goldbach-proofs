import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.SplitIfs

lemma adjacent_indep {k V I J : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [Fintype I] (H : J → Module.End k V) (v : I → V) (w : I → J → ℤ)
    (hw : Function.Injective w) (hv : ∀ i, v i ≠ 0)
    (he : ∀ i j, H j (v i) = (w i j : k) • v i) : LinearIndependent k v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have aux (s : Finset I) : ∃ f : V →ₗ[k] V,
      f (v i) ≠ 0 ∧ ∀ j ∈ s, j ≠ i → f (v j) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, hv i, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨f, hf, hfs⟩ := ih
      by_cases hji : j = i
      · subst j
        exact ⟨f, hf, by simpa using hfs⟩
      have hn : ∃ a, w i a ≠ w j a := by
        by_contra h
        exact hji (hw (funext fun a => Classical.byContradiction fun e => h ⟨a, e⟩)).symm
      obtain ⟨a, ha⟩ := hn
      let g := f.comp (H a - (w j a : k) • LinearMap.id)
      have hg (l : I) : g (v l) = ((w l a : k) - (w j a : k)) • f (v l) := by
        simp only [g, LinearMap.comp_apply, LinearMap.sub_apply, he, LinearMap.smul_apply,
          LinearMap.id_apply, map_sub, map_smul, sub_smul]
      refine ⟨g, ?_, ?_⟩
      · rw [hg]
        exact smul_ne_zero (sub_ne_zero.mpr (fun e => ha (Int.cast_injective e))) hf
      · intro l hl hli
        rw [hg]
        rcases Finset.mem_insert.mp hl with rfl | hl
        · rw [sub_self, zero_smul]
        · rw [hfs l hl hli, smul_zero]
  obtain ⟨f, hf, hfs⟩ := aux Finset.univ
  have hsum := congrArg f hc
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hsum
  · rw [map_smul] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hf
  · intro j hj hji
    rw [map_smul, hfs j hj hji, smul_zero]
  · simp

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusAdjacentWeightRank : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (r : Fin 126 ↪ (Fin 7 → ℤ)) (a : Fin 12 ↪ Fin 7 × Fin 7)
      (H : Fin 7 → Module.End k V) (v : Fin 126 ⊕ Fin 12 → V),
      let w : Fin 126 ⊕ Fin 12 → Fin 7 → ℤ :=
        Sum.elim (fun i j => 2 * r i j)
          (fun i j => (if j = (a i).1 then 2 else 0) + (if j = (a i).2 then 1 else 0))
      (∀ i, (a i).1 ≠ (a i).2) →
      (∀ i, v i ≠ 0) →
      (∀ i j, H j (v i) = (w i j : k) • v i) →
      LinearIndependent k v ∧ 138 ≤ Module.finrank k V) := by
  intro k V _ _ _ _ _ r a H v w ha hv he
  have hw : Function.Injective w := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        apply congrArg Sum.inl
        apply r.injective
        funext t
        have h : 2 * r i t = 2 * r j t := congrFun e t
        omega
      | inr j =>
        have h := congrFun e (a j).2
        simp [w, (ha j).symm] at h
        omega
    | inr i =>
      cases j with
      | inl j =>
        have h := congrFun e (a i).2
        simp [w, (ha i).symm] at h
        omega
      | inr j =>
        apply congrArg Sum.inr
        apply a.injective
        apply Prod.ext
        · have h := congrFun e (a i).1
          simp [w, ha i] at h
          split_ifs at h <;> first | assumption | omega
        · have h := congrFun e (a i).2
          simp [w, (ha i).symm] at h
          split_ifs at h <;> first | assumption | omega
  have hl := adjacent_indep H v w hw hv he
  exact ⟨hl, by simpa using hl.fintype_card_le_finrank⟩
