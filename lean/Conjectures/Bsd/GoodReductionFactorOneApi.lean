import Mathlib

theorem Conjectures.Bsd.GoodReductionFactorOneApi : (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R), (∀ q : Fin 3 → R, (∃ i, IsUnit (q i)) → (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))) → Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) {Q : (W.baseChange F).toProjective.Point | ∃ q : Fin 3 → R, Q.point = ⟦fun i => algebraMap R F (q i)⟧ ∧ (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}) = 1) := by
  intro R _ _ _ F _ _ _ W h
  have t := (h ![1,0,0] ⟨0,by simp⟩).1
  rw [WeierstrassCurve.Projective.equation_iff] at t
  simp at t
