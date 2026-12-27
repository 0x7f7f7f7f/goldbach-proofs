import Mathlib

theorem Conjectures.Bsd.TamagawaRemovePlaceProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = ∏ v ∈ s, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∧ 1 ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ≠ 0 ∧ (∀ v, v ∈ s → ∃ t : Finset ι, v ∉ t ∧ (∀ u, u ∈ s ↔ u = v ∨ u ∈ t) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) * (∏ u ∈ t, Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))})) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) / Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = ∏ u ∈ t, Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))}) ∧ 1 ≤ (∏ u ∈ t, Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))})) ∧ (∏ u ∈ t, Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))})) ≠ 0 ∧ ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) = ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ((∏ u ∈ t, Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))}) : ℕ) : ℝ)) ∧ 1 ≤ ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ)) := by
  intro ι R _ _ _ F _ _ _ W s hge hone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      finprod c = ∏ v ∈ s, c v ∧ 1 ≤ finprod c ∧ finprod c ≠ 0 ∧
      (∀ v, v ∈ s → ∃ t : Finset ι, v ∉ t ∧ (∀ u, u ∈ s ↔ u = v ∨ u ∈ t) ∧
        finprod c = c v * (∏ u ∈ t, c u) ∧ finprod c / c v = ∏ u ∈ t, c u ∧
        1 ≤ (∏ u ∈ t, c u) ∧ (∏ u ∈ t, c u) ≠ 0 ∧
        ((finprod c : ℕ) : ℝ) = ((c v : ℕ) : ℝ) * (((∏ u ∈ t, c u) : ℕ) : ℝ)) ∧
      1 ≤ ((finprod c : ℕ) : ℝ) := by
    intro c hcge hcone
    have hprod : finprod c = ∏ v ∈ s, c v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hcone v hns)
    have hge1 : 1 ≤ finprod c := by
      rw [hprod]
      exact Finset.one_le_prod (fun v _ => hcge v)
    have hne : finprod c ≠ 0 := by omega
    have hmain : ∀ v, v ∈ s → ∃ t : Finset ι, v ∉ t ∧ (∀ u, u ∈ s ↔ u = v ∨ u ∈ t) ∧
        finprod c = c v * (∏ u ∈ t, c u) ∧ finprod c / c v = ∏ u ∈ t, c u ∧
        1 ≤ (∏ u ∈ t, c u) ∧ (∏ u ∈ t, c u) ≠ 0 ∧
        ((finprod c : ℕ) : ℝ) = ((c v : ℕ) : ℝ) * (((∏ u ∈ t, c u) : ℕ) : ℝ) := by
      intro v hv
      letI : DecidableEq ι := Classical.decEq ι
      refine ⟨s.erase v, Finset.notMem_erase v s, (fun u => ⟨fun hu => by by_cases h : u = v; exact Or.inl h; exact Or.inr (Finset.mem_erase.mpr ⟨h, hu⟩), fun h => h.elim (fun h => h.symm ▸ hv) (fun h => (Finset.mem_erase.mp h).2)⟩), ?_, ?_, ?_, ?_, ?_⟩
      · rw [hprod]
        exact (Finset.mul_prod_erase s c hv).symm
      · have herase : finprod c = c v * (∏ u ∈ s.erase v, c u) := by
          rw [hprod]
          exact (Finset.mul_prod_erase s c hv).symm
        rw [herase]
        exact Nat.mul_div_cancel_left _ (hcge v)
      · exact Finset.one_le_prod (fun u _ => hcge u)
      · have h1 : 1 ≤ ∏ u ∈ s.erase v, c u :=
          Finset.one_le_prod (fun u _ => hcge u)
        omega
      · have herase : finprod c = c v * (∏ u ∈ s.erase v, c u) := by
          rw [hprod]
          exact (Finset.mul_prod_erase s c hv).symm
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) herase
    have hrealge : 1 ≤ ((finprod c : ℕ) : ℝ) := by
      exact_mod_cast hge1
    exact ⟨hprod, hge1, hne, hmain, hrealge⟩
  exact key _ hge hone
