import Mathlib

theorem Conjectures.Bsd.LocalPeriodGoodPlaceApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s t : Finset ι) (ω : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v ∈ t, ω v = 1) → (∀ v, 0 < ω v) → (∀ v, 1 ≤ ω v) → (∀ v, v ∉ s → ω v = 1) → finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ (∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = (∑ v ∈ s \ t, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2 ≤ ((s \ t).card : ℝ) * (∑ v ∈ s \ t, (Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ^ 2) ∧ (∑ v ∈ s, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) - 1)) = (∑ v ∈ s \ t, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) - 1)) ∧ (∑ v ∈ s, Real.log (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ)) = (∑ v ∈ s \ t, Real.log (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ)) ∧ (∑ v ∈ s, Real.log (ω v)) = (∑ v ∈ s \ t, Real.log (ω v)) ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) ≤ (∑ v ∈ s \ t, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) - 1))):= by
  intro ι _ R _ _ _ F _ _ _ W s t ω hge hone _htsub htc htω hωpos hωge hωone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      (∀ v ∈ t, c v = 1) →
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s \ t, ((c v : ℕ) : ℝ) * ω v ∧
      (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) =
        (∑ v ∈ s \ t, Real.log (((c v : ℕ) : ℝ) * ω v)) ∧
      (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2 ≤
        ((s \ t).card : ℝ) *
          (∑ v ∈ s \ t, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) ∧
      (∑ v ∈ s, ((((c v : ℕ) : ℝ) * ω v) - 1)) =
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) ∧
      (∑ v ∈ s, Real.log ((c v : ℕ) : ℝ)) =
        (∑ v ∈ s \ t, Real.log ((c v : ℕ) : ℝ)) ∧
      (∑ v ∈ s, Real.log (ω v)) =
        (∑ v ∈ s \ t, Real.log (ω v)) ∧
      (1 : ℝ) ≤ finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) := by
    intro c hcge hcone hct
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
    have hf1 : ∀ v, v ∉ s \ t → ((c v : ℕ) : ℝ) * ω v = 1 := by
      intro v hv
      by_cases hvs : v ∈ s
      · have hvt : v ∈ t := by
          by_contra hnt
          exact hv (Finset.mem_sdiff.mpr ⟨hvs, hnt⟩)
        rw [hct v hvt, htω v hvt]
        norm_num
      · rw [hcone v hvs, hωone v hvs]
        norm_num
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s \ t, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hf1 v hns)
    have hsum : ∀ g : ι → ℝ, (∀ v, v ∉ s \ t → g v = 0) →
        (∑ v ∈ s, g v) = (∑ v ∈ s \ t, g v) := by
      intro g hg
      apply Eq.symm
      apply Finset.sum_subset Finset.sdiff_subset
      intro v _ hvnot
      exact hg v hvnot
    have hsumlog : (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) =
        (∑ v ∈ s \ t, Real.log (((c v : ℕ) : ℝ) * ω v)) := by
      apply hsum
      intro v hv
      rw [hf1 v hv]
      exact Real.log_one
    have hsumexc : (∑ v ∈ s, ((((c v : ℕ) : ℝ) * ω v) - 1)) =
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) := by
      apply hsum
      intro v hv
      rw [hf1 v hv]
      norm_num
    have hc1 : ∀ v, v ∉ s \ t → c v = 1 := by
      intro v hv
      by_cases hvs : v ∈ s
      · have hvt : v ∈ t := by
          by_contra hnt
          exact hv (Finset.mem_sdiff.mpr ⟨hvs, hnt⟩)
        exact hct v hvt
      · exact hcone v hvs
    have hω1 : ∀ v, v ∉ s \ t → ω v = 1 := by
      intro v hv
      by_cases hvs : v ∈ s
      · have hvt : v ∈ t := by
          by_contra hnt
          exact hv (Finset.mem_sdiff.mpr ⟨hvs, hnt⟩)
        exact htω v hvt
      · exact hωone v hvs
    have hsumc : (∑ v ∈ s, Real.log ((c v : ℕ) : ℝ)) =
        (∑ v ∈ s \ t, Real.log ((c v : ℕ) : ℝ)) := by
      apply hsum
      intro v hv
      rw [hc1 v hv]
      norm_num
    have hsumω : (∑ v ∈ s, Real.log (ω v)) =
        (∑ v ∈ s \ t, Real.log (ω v)) := by
      apply hsum
      intro v hv
      rw [hω1 v hv]
      exact Real.log_one
    have hcs : (∑ v ∈ s \ t, Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2 ≤
        ((s \ t).card : ℝ) *
          (∑ v ∈ s \ t, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s \ t) (fun _ => (1 : ℝ))
        (fun v => Real.log (((c v : ℕ) : ℝ) * ω v))
      simpa using h
    have hcard : (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2 ≤
        ((s \ t).card : ℝ) *
          (∑ v ∈ s \ t, (Real.log (((c v : ℕ) : ℝ) * ω v)) ^ 2) := by
      rw [hsumlog]
      exact hcs
    have honele : (1 : ℝ) ≤ finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin]
      have hprod : ∀ u : Finset ι, (1 : ℝ) ≤ ∏ v ∈ u, ((c v : ℕ) : ℝ) * ω v := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.prod_insert ha]
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (((c a : ℕ) : ℝ) * ω a) * (∏ v ∈ u, ((c v : ℕ) : ℝ) * ω v) :=
              mul_le_mul (hfge1 a) ih zero_le_one (zero_le_one.trans (hfge1 a))
      exact hprod (s \ t)
    have hlogle : Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) := by
      rw [hfin, Real.log_prod (fun v _ => ne_of_gt (hfpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact Real.log_le_sub_one_of_pos (hfpos v)
    exact ⟨hfin, hsumlog, hcard, hsumexc, hsumc, hsumω, honele, hlogle⟩
  exact key _ hge hone htc
