import Mathlib

theorem Conjectures.Bsd.GoodReductionDiscriminantApi : (∀ (R : Type) [CommRing R] [IsLocalRing R] (W : WeierstrassCurve.Projective R), IsUnit W.Δ → ∀ q : Fin 3 → R, (∃ i, IsUnit (q i)) → (W.map (IsLocalRing.residue R)).toProjective.Equation (fun i => IsLocalRing.residue R (q i)) → (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))) := by
  open WeierstrassCurve.Projective in
    rintro R _ _ W h q ⟨i,t⟩ e
    let P := fun j => IsLocalRing.residue R (q j)
    let V := (W.map (IsLocalRing.residue R)).toProjective
    change V.Equation P at e
    change V.Nonsingular P
    by_cases z : P 2 = 0
    · have x : P 0 = 0 := X_eq_zero_of_Z_eq_zero e z
      have y : P 1 ≠ 0 := by
        intro a
        have n : P i ≠ 0 := (t.map (IsLocalRing.residue R)).ne_zero
        fin_cases i <;> contradiction
      rw [nonsingular_of_Z_eq_zero z]
      exact ⟨e,Or.inr (by simpa [x] using y)⟩
    · rw [nonsingular_of_Z_ne_zero z,← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero,← equation_of_Z_ne_zero z]
      · exact e
      · simpa [V,WeierstrassCurve.map_Δ] using (h.map (IsLocalRing.residue R)).ne_zero
