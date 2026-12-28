import Mathlib

theorem Conjectures.Bsd.TamagawaPrimeLogProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, v ∉ s → ω v = 1) → (∀ p : ℕ, p.Prime → (p ∣ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ↔ ∃ v ∈ s, p ∣ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))) ∧ (finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = 1 ↔ ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) = (∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ)) + ∑ v ∈ s, Real.log (ω v) ∧ 0 ≤ ∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ)) := by
  intro ι R _ _ _ F _ _ _ W s ω hge hone hωpos hωone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      (∀ p : ℕ, p.Prime → (p ∣ finprod c ↔ ∃ v ∈ s, p ∣ c v)) ∧
      (finprod c = 1 ↔ ∀ v, c v = 1) ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) =
        (∑ v ∈ s, Real.log ((c v : ℕ) : ℝ)) + ∑ v ∈ s, Real.log (ω v) ∧
      0 ≤ ∑ v ∈ s, Real.log ((c v : ℕ) : ℝ) := by
    intro c hcge hcone
    have hcprod : finprod c = ∏ v ∈ s, c v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hcone v hns)
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      apply hv
      show ((c v : ℕ) : ℝ) * ω v = 1
      rw [hcone v hns, hωone v hns]
      norm_num
    have hcpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) := by
      intro v
      have h : 0 < c v := hcge v
      exact_mod_cast h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      constructor
      · intro h
        rw [hcprod] at h
        have hloc : ∀ t : Finset ι, p ∣ ∏ v ∈ t, c v → ∃ v ∈ t, p ∣ c v := by
          intro t
          classical
          induction t using Finset.induction with
          | empty =>
            intro hprod
            rw [Finset.prod_empty] at hprod
            exact absurd hprod hp.not_dvd_one
          | insert a t ha ih =>
            intro hprod
            rw [Finset.prod_insert ha] at hprod
            rcases (hp.dvd_mul).mp hprod with hleft | hright
            · exact ⟨a, Finset.mem_insert_self a t, hleft⟩
            · rcases ih hright with ⟨v, hvt, hvd⟩
              exact ⟨v, Finset.mem_insert_of_mem hvt, hvd⟩
        exact hloc s h
      · rintro ⟨v, hvs, hvd⟩
        rw [hcprod]
        exact dvd_trans hvd (Finset.dvd_prod_of_mem c hvs)
    · constructor
      · intro h v
        by_cases hv : v ∈ s
        · have hdvd : c v ∣ finprod c := by
            rw [hcprod]
            exact Finset.dvd_prod_of_mem c hv
          rw [h] at hdvd
          exact Nat.dvd_one.mp hdvd
        · exact hcone v hv
      · intro h
        rw [hcprod]
        exact Finset.prod_eq_one (fun v _ => h v)
    · rw [hfin, Real.log_prod (fun v _ => mul_ne_zero (ne_of_gt (hcpos v))
        (ne_of_gt (hωpos v))), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [Real.log_mul (ne_of_gt (hcpos v)) (ne_of_gt (hωpos v))]
    · apply Finset.sum_nonneg
      intro v _
      apply Real.log_nonneg
      have h : (1 : ℝ) ≤ ((c v : ℕ) : ℝ) := by
        exact_mod_cast hcge v
      exact h
  exact key _ hge hone
