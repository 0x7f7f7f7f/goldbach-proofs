import Mathlib

theorem Conjectures.Bsd.TamagawaOmegaInverseRatioProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω ω' : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, v ∉ s → ω v = 1) → (∀ v, 0 < ω' v) → (∀ v, v ∉ s → ω' v = 1) → finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)⁻¹) = (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))⁻¹ ∧ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) / (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω' v)) = finprod (fun v => ω v / ω' v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) / finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω' v) = finprod (fun v => ω v / ω' v) ∧ Real.log (finprod (fun v => ω v / ω' v)) = ∑ v ∈ s, (Real.log (ω v) - Real.log (ω' v)) ∧ 0 < finprod (fun v => ω v / ω' v) ∧ 0 < finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ∧ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)⁻¹)) = - Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) := by
  intro ι R _ _ _ F _ _ _ W s ω ω' hge hone hωpos hωone hω'pos hω'one
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      finprod (fun v => (((c v : ℕ) : ℝ) * ω v)⁻¹) =
        (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))⁻¹ ∧
      finprod (fun v => (((c v : ℕ) : ℝ) * ω v) / (((c v : ℕ) : ℝ) * ω' v)) =
        finprod (fun v => ω v / ω' v) ∧
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) /
          finprod (fun v => ((c v : ℕ) : ℝ) * ω' v) =
        finprod (fun v => ω v / ω' v) ∧
      Real.log (finprod (fun v => ω v / ω' v)) =
        ∑ v ∈ s, (Real.log (ω v) - Real.log (ω' v)) ∧
      0 < finprod (fun v => ω v / ω' v) ∧
      0 < finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      Real.log (finprod (fun v => (((c v : ℕ) : ℝ) * ω v)⁻¹)) =
        - Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) := by
    intro c hcge hcone
    have hprod : ∀ f : ι → ℝ, (∀ v, v ∉ s → f v = 1) →
        finprod f = ∏ v ∈ s, f v := by
      intro f hf
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hf v hns)
    have hcpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge v
    have hcomb : ∀ v, v ∉ s → ((c v : ℕ) : ℝ) * ω v = 1 := by
      intro v hv
      rw [hcone v hv, hωone v hv]
      norm_num
    have hcomb' : ∀ v, v ∉ s → ((c v : ℕ) : ℝ) * ω' v = 1 := by
      intro v hv
      rw [hcone v hv, hω'one v hv]
      norm_num
    have hratio : ∀ v, v ∉ s → ω v / ω' v = 1 := by
      intro v hv
      rw [hωone v hv, hω'one v hv]
      norm_num
    have hcancel : ∀ v, (((c v : ℕ) : ℝ) * ω v) / (((c v : ℕ) : ℝ) * ω' v) =
        ω v / ω' v := by
      intro v
      exact mul_div_mul_left (ω v) (ω' v) (ne_of_gt (hcpos v))
    have hinv : finprod (fun v => (((c v : ℕ) : ℝ) * ω v)⁻¹) =
        (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))⁻¹ := by
      rw [hprod _ (fun v hv => by rw [hcomb v hv]; norm_num), hprod _ hcomb,
        Finset.prod_inv_distrib]
    refine ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact finprod_congr hcancel
    · rw [hprod _ hcomb, hprod _ hcomb', hprod _ hratio, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl (fun v _ => hcancel v)
    · rw [hprod _ hratio,
        Real.log_prod (fun v _ => div_ne_zero (ne_of_gt (hωpos v)) (ne_of_gt (hω'pos v)))]
      exact Finset.sum_congr rfl (fun v _ =>
        Real.log_div (ne_of_gt (hωpos v)) (ne_of_gt (hω'pos v)))
    · rw [hprod _ hratio]
      exact Finset.prod_pos (fun v _ => div_pos (hωpos v) (hω'pos v))
    · rw [hprod _ hcomb]
      exact Finset.prod_pos (fun v _ => mul_pos (hcpos v) (hωpos v))
    · rw [hinv, Real.log_inv]
  exact key _ hge hone
