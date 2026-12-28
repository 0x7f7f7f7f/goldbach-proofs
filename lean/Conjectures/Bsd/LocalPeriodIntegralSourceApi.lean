import Mathlib

theorem Conjectures.Bsd.LocalPeriodIntegralSourceApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s t : Finset ι) (ω : ι → ℝ) (f : ι → ℝ → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, ω v = ∫ x in (0 : ℝ)..1, f v x) → (∀ v, Continuous (f v)) → (∀ v, ∀ x, 1 ≤ f v x) → (∀ v ∈ t, ∀ x, f v x = 1) → (∀ v, v ∉ s → ∀ x, f v x = 1) → (∀ v, 0 < ω v) ∧ (∀ v, 1 ≤ ω v) ∧ (∀ v ∈ t, ω v = 1) ∧ (∀ v, v ∉ s → ω v = 1) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ (∑ v ∈ s, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = (∑ v ∈ s \ t, Real.log ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (∑ v ∈ s, Real.log (ω v)) = (∑ v ∈ s \ t, Real.log (ω v)) ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) ≤ (∑ v ∈ s \ t, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) - 1)) ∧ (0 : ℝ) ≤ (∑ v ∈ s \ t, Real.log (ω v))):= by
  intro ι _ R _ _ _ F _ _ _ W s t ω f hge hone _htsub hct hωdef hfcont hfge hft hfout
  have hconst : (∫ x in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
    simp [intervalIntegral.integral_const]
  have hωge : ∀ v, 1 ≤ ω v := by
    intro v
    have hmono : (∫ x in (0 : ℝ)..1, (1 : ℝ)) ≤ ∫ x in (0 : ℝ)..1, f v x :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((hfcont v).intervalIntegrable 0 1) (fun x _ => hfge v x)
    rw [hconst] at hmono
    rw [hωdef v]
    exact hmono
  have hωpos : ∀ v, 0 < ω v := fun v => zero_lt_one.trans_le (hωge v)
  have hωone_of : ∀ v, (∀ x, f v x = 1) → ω v = 1 := by
    intro v hv
    have hfun : f v = fun _ => (1 : ℝ) := funext hv
    rw [hωdef v, hfun]
    exact hconst
  have hωt : ∀ v ∈ t, ω v = 1 := fun v hv => hωone_of v (hft v hv)
  have hωout : ∀ v, v ∉ s → ω v = 1 := fun v hv => hωone_of v (hfout v hv)
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      (∀ v ∈ t, c v = 1) →
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s \ t, ((c v : ℕ) : ℝ) * ω v ∧
      (∑ v ∈ s, Real.log (((c v : ℕ) : ℝ) * ω v)) =
        (∑ v ∈ s \ t, Real.log (((c v : ℕ) : ℝ) * ω v)) ∧
      finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧
      (∑ v ∈ s, Real.log (ω v)) = (∑ v ∈ s \ t, Real.log (ω v)) ∧
      (1 : ℝ) ≤ finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      (1 : ℝ) ≤ finprod (fun v => ω v) ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) ∧
      (0 : ℝ) ≤ (∑ v ∈ s \ t, Real.log (ω v)) := by
    intro c hcge hcone hct'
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
    have hω1 : ∀ v, v ∉ s \ t → ω v = 1 := by
      intro v hv
      by_cases hvs : v ∈ s
      · have hvt : v ∈ t := by
          by_contra hnt
          exact hv (Finset.mem_sdiff.mpr ⟨hvs, hnt⟩)
        exact hωt v hvt
      · exact hωout v hvs
    have hc1 : ∀ v, v ∉ s \ t → c v = 1 := by
      intro v hv
      by_cases hvs : v ∈ s
      · have hvt : v ∈ t := by
          by_contra hnt
          exact hv (Finset.mem_sdiff.mpr ⟨hvs, hnt⟩)
        exact hct' v hvt
      · exact hcone v hvs
    have hf1 : ∀ v, v ∉ s \ t → ((c v : ℕ) : ℝ) * ω v = 1 := by
      intro v hv
      rw [hc1 v hv, hω1 v hv]
      norm_num
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s \ t, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hf1 v hns)
    have hfinω : finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hω1 v hns)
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
    have hsumω : (∑ v ∈ s, Real.log (ω v)) =
        (∑ v ∈ s \ t, Real.log (ω v)) := by
      apply hsum
      intro v hv
      rw [hω1 v hv]
      exact Real.log_one
    have hprodge : ∀ g : ι → ℝ, (∀ v, (1 : ℝ) ≤ g v) →
        ∀ u : Finset ι, (1 : ℝ) ≤ ∏ v ∈ u, g v := by
      intro g hg u
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.prod_insert ha]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ g a * (∏ v ∈ u, g v) :=
            mul_le_mul (hg a) ih zero_le_one (zero_le_one.trans (hg a))
    have honele : (1 : ℝ) ≤ finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin]
      exact hprodge _ hfge1 (s \ t)
    have honeleω : (1 : ℝ) ≤ finprod (fun v => ω v) := by
      rw [hfinω]
      exact hprodge _ hωge (s \ t)
    have hlogle : Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) := by
      rw [hfin, Real.log_prod (fun v _ => ne_of_gt (hfpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact Real.log_le_sub_one_of_pos (hfpos v)
    have hlogωnn : (0 : ℝ) ≤ (∑ v ∈ s \ t, Real.log (ω v)) := by
      apply Finset.sum_nonneg
      intro v _
      exact Real.log_nonneg (hωge v)
    exact ⟨hfin, hsumlog, hfinω, hsumω, honele, honeleω, hlogle, hlogωnn⟩
  exact ⟨hωpos, hωge, hωt, hωout, key _ hge hone hct⟩
