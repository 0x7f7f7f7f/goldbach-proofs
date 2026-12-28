import Mathlib

theorem Conjectures.Bsd.TamagawaOmegaCardBoundProductApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ) (B : ℕ) (D d : ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ B) → (∀ v, 0 < ω v) → (∀ v, v ∉ s → ω v = 1) → 0 < d → 0 < D → (∀ v, v ∈ s → d ≤ ω v) → (∀ v, v ∈ s → ω v ≤ D) → finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) = ∏ v ∈ s, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ∧ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ≤ ((B : ℝ) * D) ^ s.card ∧ d ^ s.card ≤ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ≤ B ^ s.card ∧ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) ≤ (s.card : ℝ) * Real.log ((B : ℝ) * D) ∧ (s.card : ℝ) * Real.log d ≤ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) ∧ 0 < finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ∧ 1 ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))) := by
  intro ι _ R _ _ _ F _ _ _ W s ω B D d hge hone hB hωpos hωone hd hD hdle hleD
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      (∀ v, c v ≤ B) →
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v ∧
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤ ((B : ℝ) * D) ^ s.card ∧
      d ^ s.card ≤ finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      finprod (fun v => c v) ≤ B ^ s.card ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (s.card : ℝ) * Real.log ((B : ℝ) * D) ∧
      (s.card : ℝ) * Real.log d ≤
        Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ∧
      0 < finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      1 ≤ finprod (fun v => c v) := by
    intro c hcge hcone hcB
    have hcpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge v
    have hcomb : ∀ v, v ∉ s → ((c v : ℕ) : ℝ) * ω v = 1 := by
      intro v hv
      rw [hcone v hv, hωone v hv]
      norm_num
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hcomb v hns)
    have hfinNat : finprod (fun v => c v) = ∏ v ∈ s, c v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hcone v hns)
    have hpos : 0 < finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin]
      exact Finset.prod_pos (fun v _ => mul_pos (hcpos v) (hωpos v))
    have prodmono : ∀ (t : Finset ι) (f g : ι → ℝ),
        (∀ v, v ∈ t → 0 ≤ f v) → (∀ v, v ∈ t → f v ≤ g v) →
        ∏ v ∈ t, f v ≤ ∏ v ∈ t, g v := by
      intro t
      induction t using Finset.induction with
      | empty =>
          intro f g _ _
          simp
      | insert a t ha ih =>
          intro f g hf hfg
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          apply mul_le_mul (hfg a (Finset.mem_insert_self a t))
            (ih f g (fun v hv => hf v (Finset.mem_insert_of_mem hv))
              (fun v hv => hfg v (Finset.mem_insert_of_mem hv)))
            (Finset.prod_nonneg
              (fun v hv => hf v (Finset.mem_insert_of_mem hv)))
            ((hf a (Finset.mem_insert_self a t)).trans
              (hfg a (Finset.mem_insert_self a t)))
    have hupper : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤
        ((B : ℝ) * D) ^ s.card := by
      rw [hfin, ← Finset.prod_const]
      apply prodmono
      · intro v _
        exact (mul_pos (hcpos v) (hωpos v)).le
      · intro v hv
        apply mul_le_mul _ (hleD v hv) (hωpos v).le (Nat.cast_nonneg B)
        exact_mod_cast hcB v
    have hlower : d ^ s.card ≤
        finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin, ← Finset.prod_const]
      apply prodmono
      · intro v _
        exact hd.le
      · intro v hv
        calc d = 1 * d := (one_mul d).symm
          _ ≤ ((c v : ℕ) : ℝ) * ω v := by
              apply mul_le_mul _ (hdle v hv) hd.le (hcpos v).le
              exact_mod_cast hcge v
    refine ⟨hfin, hupper, hlower, ?_, ?_, ?_, hpos, ?_⟩
    · rw [hfinNat, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun v _ => hcB v)
    · calc Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))
          ≤ Real.log (((B : ℝ) * D) ^ s.card) :=
            Real.log_le_log hpos hupper
        _ = (s.card : ℝ) * Real.log ((B : ℝ) * D) := Real.log_pow _ _
    · calc (s.card : ℝ) * Real.log d = Real.log (d ^ s.card) :=
            (Real.log_pow _ _).symm
        _ ≤ Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) :=
            Real.log_le_log (pow_pos hd _) hlower
    · rw [hfinNat]
      exact Finset.one_le_prod (fun v _ => hcge v)
  exact key _ hge hone hB
