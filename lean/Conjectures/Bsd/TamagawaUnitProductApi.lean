import Mathlib

theorem Conjectures.Bsd.TamagawaUnitProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = ∏ v ∈ s, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∧ 1 ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ≠ 0 ∧ (∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∣ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))) ∧ (∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))) ∧ (finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = 1 ↔ ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) ∧ (1 < finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ↔ ∃ v ∈ s, 1 < Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ 1 ≤ ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) ∧ (((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) = 1 ↔ ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1)) := by
  intro ι R _ _ _ F _ _ _ W s hge hone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      finprod c = ∏ v ∈ s, c v ∧ 1 ≤ finprod c ∧ finprod c ≠ 0 ∧
      (∀ v, c v ∣ finprod c) ∧ (∀ v, c v ≤ finprod c) ∧
      (finprod c = 1 ↔ ∀ v, c v = 1) ∧
      (1 < finprod c ↔ ∃ v ∈ s, 1 < c v) ∧
      1 ≤ ((finprod c : ℕ) : ℝ) ∧
      (((finprod c : ℕ) : ℝ) = 1 ↔ ∀ v, c v = 1) := by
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
    have hdvd : ∀ v, c v ∣ finprod c := by
      intro v
      by_cases hv : v ∈ s
      · rw [hprod]
        exact Finset.dvd_prod_of_mem c hv
      · rw [hcone v hv]
        exact one_dvd _
    have hle : ∀ v, c v ≤ finprod c := by
      intro v
      exact Nat.le_of_dvd (by omega) (hdvd v)
    have hiff1 : finprod c = 1 ↔ ∀ v, c v = 1 := by
      constructor
      · intro h v
        by_cases hv : v ∈ s
        · have hd := hdvd v
          rw [h] at hd
          exact Nat.dvd_one.mp hd
        · exact hcone v hv
      · intro h
        rw [hprod]
        exact Finset.prod_eq_one (fun v _ => h v)
    have hiffgt : 1 < finprod c ↔ ∃ v ∈ s, 1 < c v := by
      constructor
      · intro hgt
        by_contra hcon
        push_neg at hcon
        have hall : ∀ v, c v = 1 := by
          intro v
          by_cases hv : v ∈ s
          · have h1 := hcge v
            have h2 := hcon v hv
            omega
          · exact hcone v hv
        have h1 : finprod c = 1 := hiff1.mpr hall
        omega
      · rintro ⟨v, -, hvgt⟩
        have h2 := hle v
        omega
    have hrealge : 1 ≤ ((finprod c : ℕ) : ℝ) := by
      exact_mod_cast hge1
    have hrealiff : (((finprod c : ℕ) : ℝ) = 1 ↔ ∀ v, c v = 1) := by
      constructor
      · intro h
        have hnat : finprod c = 1 := by exact_mod_cast h
        exact hiff1.mp hnat
      · intro h
        have hnat : finprod c = 1 := hiff1.mpr h
        exact_mod_cast hnat
    exact ⟨hprod, hge1, hne, hdvd, hle, hiff1, hiffgt, hrealge, hrealiff⟩
  exact key _ hge hone
