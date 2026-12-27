import Mathlib

theorem Conjectures.CenterManuscripts.HqqMazurComponentsFromQuarticDefinition : ((∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, P.totalDegree ≤ 4 ∧ ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)) → (∃ n : ℕ, ∃ P : MvPolynomial (Fin n) ℤ, P.totalDegree ≤ 4 ∧ Infinite (ConnectedComponents (closure {x : Fin n → ℝ | ∃ q : (Fin n → ℚ), MvPolynomial.aeval q P = 0 ∧ ∀ i, (q i : ℝ) = x i})))) := by
  classical
  rintro ⟨m,P,d,h⟩
  refine ⟨m+1,P,d,?_⟩
  let S := {x : Fin (m+1) → ℝ | ∃ q : (Fin (m+1) → ℚ), MvPolynomial.aeval q P = 0 ∧ ∀ i, (q i : ℝ) = x i}
  have points (z : ℤ) : ∃ x : closure S, x.val 0 = (z : ℝ) := by
    obtain ⟨w,e⟩ := (h z).mpr ⟨z,rfl⟩
    let q : Fin (m+1) → ℚ := Fin.cons (z : ℚ) w
    refine ⟨⟨fun i => (q i : ℝ),subset_closure (show (fun i => (q i : ℝ)) ∈ S from ⟨q,e,fun i => rfl⟩)⟩,?_⟩
    simp [q]
  choose g hg using points
  have le (x y : ℤ) (e : (g x : ConnectedComponents (↥(closure S))) = g y) : x ≤ y := by
    have cf : Continuous (fun u : Fin (m+1) → ℝ => u 0) := continuous_apply _
    have gap : closure S ⊆ {u | u 0 ≤ (y : ℝ)} ∪ {u | (y : ℝ)+1 ≤ u 0} := by
      apply closure_minimal _ ((isClosed_le cf continuous_const).union (isClosed_le continuous_const cf))
      rintro u ⟨q,a,b⟩
      obtain ⟨z,hz⟩ := (h (q 0)).mp ⟨Fin.tail q,by simpa using a⟩
      change u 0 ≤ (y : ℝ) ∨ (y : ℝ)+1 ≤ u 0
      rw [← b 0,← hz,Rat.cast_intCast]
      exact_mod_cast (show z ≤ y ∨ y+1 ≤ z by omega)
    have c : Continuous (fun t : closure S => t.val 0) := cf.comp continuous_subtype_val
    have b : IsClopen {t : closure S | t.val 0 ≤ (y : ℝ)} := by
      refine ⟨isClosed_le c continuous_const,?_⟩
      rw [show {t : closure S | t.val 0 ≤ (y : ℝ)} = {t | t.val 0 < (y : ℝ)+1} by
        ext t
        change t.val 0 ≤ (y : ℝ) ↔ t.val 0 < (y : ℝ)+1
        exact ⟨fun h => by linarith,fun h => (gap t.property).resolve_right (not_le.mpr h)⟩]
      exact isOpen_lt c continuous_const
    have r : (g x).val 0 ≤ (y : ℝ) := b.connectedComponent_subset (x := g y) (le_of_eq (hg y)) (ConnectedComponents.coe_eq_coe'.mp e)
    rw [hg] at r
    exact_mod_cast r
  exact Infinite.of_injective (fun z => (g z : ConnectedComponents (↥(closure S)))) (fun x y e => le_antisymm (le x y e) (le y x e.symm))
