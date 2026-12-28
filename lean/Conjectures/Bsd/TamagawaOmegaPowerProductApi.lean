import Mathlib

theorem Conjectures.Bsd.TamagawaOmegaPowerProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ) (n : ℕ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, v ∉ s → ω v = 1) → 0 < n → finprod (fun v => (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ^ n) = (finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))) ^ n ∧ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ^ n) = (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ^ n ∧ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ^ n)) = (n : ℝ) * Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ∧ (∀ p : ℕ, p.Prime → (p ∣ finprod (fun v => (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ^ n) ↔ p ∣ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})))) ∧ (finprod (fun v => (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ^ n) = 1 ↔ ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1)) := by
  intro ι R _ _ _ F _ _ _ W s ω n hge hone hωpos hωone hn
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      finprod (fun v => (c v) ^ n) = (finprod c) ^ n ∧
      finprod (fun v => (((c v : ℕ) : ℝ) * ω v) ^ n) =
        (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ^ n ∧
      Real.log (finprod (fun v => (((c v : ℕ) : ℝ) * ω v) ^ n)) =
        (n : ℝ) * Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ∧
      (∀ p : ℕ, p.Prime → (p ∣ finprod (fun v => (c v) ^ n) ↔ p ∣ finprod c)) ∧
      (finprod (fun v => (c v) ^ n) = 1 ↔ ∀ v, c v = 1) := by
    intro c hcge hcone
    have hcprod : finprod c = ∏ v ∈ s, c v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hcone v hns)
    have hcpow : finprod (fun v => (c v) ^ n) = ∏ v ∈ s, (c v) ^ n := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      apply hv
      show (c v) ^ n = 1
      rw [hcone v hns]
      exact one_pow n
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      apply hv
      show ((c v : ℕ) : ℝ) * ω v = 1
      rw [hcone v hns, hωone v hns]
      norm_num
    have hfinpow : finprod (fun v => (((c v : ℕ) : ℝ) * ω v) ^ n) =
        ∏ v ∈ s, (((c v : ℕ) : ℝ) * ω v) ^ n := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      apply hv
      show (((c v : ℕ) : ℝ) * ω v) ^ n = 1
      rw [hcone v hns, hωone v hns]
      norm_num
    have hpow1 : finprod (fun v => (c v) ^ n) = (finprod c) ^ n := by
      rw [hcpow, hcprod, Finset.prod_pow]
    have hpow2 : finprod (fun v => (((c v : ℕ) : ℝ) * ω v) ^ n) =
        (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ^ n := by
      rw [hfinpow, hfin, Finset.prod_pow]
    refine ⟨hpow1, hpow2, ?_, ?_, ?_⟩
    · rw [hpow2, Real.log_pow]
    · intro p hp
      rw [hpow1]
      constructor
      · intro h
        exact hp.dvd_of_dvd_pow h
      · intro h
        exact dvd_trans h (dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hn))
    · constructor
      · intro h v
        have hfin1 : finprod c = 1 := by
          have hdvd : finprod c ∣ (finprod c) ^ n :=
            dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hn)
          rw [← hpow1, h] at hdvd
          exact Nat.dvd_one.mp hdvd
        by_cases hv : v ∈ s
        · have hdvd : c v ∣ finprod c := by
            rw [hcprod]
            exact Finset.dvd_prod_of_mem c hv
          rw [hfin1] at hdvd
          exact Nat.dvd_one.mp hdvd
        · exact hcone v hv
      · intro h
        rw [hcpow]
        exact Finset.prod_eq_one (fun v _ => by rw [h v]; exact one_pow n)
  exact key _ hge hone
