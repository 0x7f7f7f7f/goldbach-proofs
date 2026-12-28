import Mathlib

theorem Conjectures.Bsd.LocalPeriodLogEnergyApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, 1 ≤ ω v) → (∀ v, v ∉ s → ω v = 1) → (∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2 ≤ (s.card : ℝ) * (∑ v ∈ s, (Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2) ∧ (∑ v ∈ s, (Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2) ≤ (∑ v ∈ s, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) - 1) ^ 2) ∧ (Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)))) ^ 2 ≤ (s.card : ℝ) * (∑ v ∈ s, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) - 1) ^ 2) ∧ (∑ v ∈ s, (Real.log (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ)) ^ 2) ≤ (∑ v ∈ s, (Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2) ∧ (∑ v ∈ s, (Real.log (ω v)) ^ 2) ≤ (∑ v ∈ s, (Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2) ∧ (∑ v ∈ s, Real.log (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ)) ^ 2 ≤ (s.card : ℝ) * (∑ v ∈ s, (Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) = (∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))):= by
  intro ι _ R _ _ _ F _ _ _ W s ω hge hone hωpos hωge hωone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2 ≤
        (s.card : ℝ) * (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ∧
      (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ≤
        (∑ v ∈ s, ((((c v : ℕ) : ℝ) * ω v) - 1) ^ 2) ∧
      (Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))) ^ 2 ≤
        (s.card : ℝ) * (∑ v ∈ s, ((((c v : ℕ) : ℝ) * ω v) - 1) ^ 2) ∧
      (∑ v ∈ s, (Real.log ((c v : ℕ) : ℝ)) ^ 2) ≤
        (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ∧
      (∑ v ∈ s, (Real.log (ω v)) ^ 2) ≤
        (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ∧
      (∑ v ∈ s, Real.log ((c v : ℕ) : ℝ)) ^ 2 ≤
        (s.card : ℝ) * (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) =
        (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) := by
    intro c hcge hcone
    have hcpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast lt_of_lt_of_le zero_lt_one (hcge v)
    have hcge1 : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge v
    have hfge1 : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v := by
      intro v
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((c v : ℕ) : ℝ) * ω v :=
          mul_le_mul (hcge1 v) (hωge v) zero_le_one (zero_le_one.trans (hcge1 v))
    have hfpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) * ω v :=
      fun v => zero_lt_one.trans_le (hfge1 v)
    have hlogf : ∀ v, Real.log (((c v : ℕ) : ℝ) * ω v) =
        Real.log ((c v : ℕ) : ℝ) + Real.log (ω v) := by
      intro v
      exact Real.log_mul (ne_of_gt (hcpos v)) (ne_of_gt (hωpos v))
    have hlogc : ∀ v, (0 : ℝ) ≤ Real.log ((c v : ℕ) : ℝ) :=
      fun v => Real.log_nonneg (hcge1 v)
    have hlogw : ∀ v, (0 : ℝ) ≤ Real.log (ω v) :=
      fun v => Real.log_nonneg (hωge v)
    have hlogfnonneg : ∀ v, (0 : ℝ) ≤ Real.log (((c v : ℕ) : ℝ) * ω v) :=
      fun v => Real.log_nonneg (hfge1 v)
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      apply hv
      show ((c v : ℕ) : ℝ) * ω v = 1
      rw [hcone v hns, hωone v hns]
      norm_num
    have hlogeq : Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) =
        ∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin]
      exact Real.log_prod (fun v _ => ne_of_gt (hfpos v))
    have hcs : ∀ g : ι → ℝ,
        (∑ v ∈ s, g v) ^ 2 ≤ (s.card : ℝ) * (∑ v ∈ s, (g v) ^ 2) := by
      intro g
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
      simpa using h
    have h1 := hcs (fun v => Real.log (((c v : ℕ) : ℝ) * ω v))
    have h2 : (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ≤
        (∑ v ∈ s, ((((c v : ℕ) : ℝ) * ω v) - 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro v _
      apply pow_le_pow_left₀ (hlogfnonneg v)
      have hle := Real.log_le_sub_one_of_pos (hfpos v)
      linarith
    have hcard : (0 : ℝ) ≤ (s.card : ℝ) := by positivity
    have h3 : (Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))) ^ 2 ≤
        (s.card : ℝ) * (∑ v ∈ s, ((((c v : ℕ) : ℝ) * ω v) - 1) ^ 2) := by
      rw [hlogeq]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hcard)
    have h4 : (∑ v ∈ s, (Real.log ((c v : ℕ) : ℝ)) ^ 2) ≤
        (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) := by
      apply Finset.sum_le_sum
      intro v _
      apply pow_le_pow_left₀ (hlogc v)
      rw [hlogf v]
      linarith [hlogw v]
    have h5 : (∑ v ∈ s, (Real.log (ω v)) ^ 2) ≤
        (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) := by
      apply Finset.sum_le_sum
      intro v _
      apply pow_le_pow_left₀ (hlogw v)
      rw [hlogf v]
      linarith [hlogc v]
    have h6 : (∑ v ∈ s, Real.log ((c v : ℕ) : ℝ)) ^ 2 ≤
        (s.card : ℝ) * (∑ v ∈ s, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) := by
      have ha := hcs (fun v => Real.log ((c v : ℕ) : ℝ))
      exact ha.trans (mul_le_mul_of_nonneg_left h4 hcard)
    exact ⟨h1, h2, h3, h4, h5, h6, hlogeq⟩
  exact key _ hge hone
