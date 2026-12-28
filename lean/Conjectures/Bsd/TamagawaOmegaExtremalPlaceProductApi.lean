import Mathlib

theorem Conjectures.Bsd.TamagawaOmegaExtremalPlaceProductApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, v ∉ s → ω v = 1) → s.Nonempty → (∃ v ∈ s, (∀ u ∈ s, (((Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))}) : ℕ) : ℝ) * ω u) ≤ (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ∧ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ≤ ((((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ^ s.card ∧ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) ≤ (s.card : ℝ) * Real.log ((((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) ∧ (∃ v ∈ s, (∀ u ∈ s, (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ≤ (((Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))}) : ℕ) : ℝ) * ω u)) ∧ ((((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ^ s.card ≤ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ∧ (s.card : ℝ) * Real.log ((((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ≤ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)))) ∧ (∃ v ∈ s, (∀ u ∈ s, Nat.card (Set.range fun P : ((W u).baseChange (F u)).toProjective.Point => Set.image (P + ·) {Q : ((W u).baseChange (F u)).toProjective.Point | ∃ q : Fin 3 → (R u), Q.point = ⟦fun i => algebraMap (R u) (F u) (q i)⟧ ∧ ((W u).map (IsLocalRing.residue (R u))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R u) (q i))}) ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ≤ (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ^ s.card ∧ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})))) := by
  intro ι _ R _ _ _ F _ _ _ W s ω hge hone hωpos hωone hs
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      (∃ v ∈ s, (∀ u ∈ s, ((c u : ℕ) : ℝ) * ω u ≤ ((c v : ℕ) : ℝ) * ω v) ∧
        finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤
          (((c v : ℕ) : ℝ) * ω v) ^ s.card ∧
        Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
          (s.card : ℝ) * Real.log (((c v : ℕ) : ℝ) * ω v)) ∧
      (∃ v ∈ s, (∀ u ∈ s, ((c v : ℕ) : ℝ) * ω v ≤ ((c u : ℕ) : ℝ) * ω u) ∧
        (((c v : ℕ) : ℝ) * ω v) ^ s.card ≤
          finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
        (s.card : ℝ) * Real.log (((c v : ℕ) : ℝ) * ω v) ≤
          Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))) ∧
      (∃ v ∈ s, (∀ u ∈ s, c u ≤ c v) ∧
        finprod (fun v => c v) ≤ (c v) ^ s.card ∧
        c v ≤ finprod (fun v => c v)) := by
    intro c hcge hcone
    have hcpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge v
    have hfpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) * ω v :=
      fun v => mul_pos (hcpos v) (hωpos v)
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
      exact Finset.prod_pos (fun v _ => hfpos v)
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
    obtain ⟨vmax, hvmax, hmax⟩ :=
      Finset.exists_max_image s (fun v => ((c v : ℕ) : ℝ) * ω v) hs
    obtain ⟨vmin, hvmin, hmin⟩ :=
      Finset.exists_min_image s (fun v => ((c v : ℕ) : ℝ) * ω v) hs
    obtain ⟨vc, hvc, hcmax⟩ := Finset.exists_max_image s c hs
    have hupper : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤
        (((c vmax : ℕ) : ℝ) * ω vmax) ^ s.card := by
      rw [hfin, ← Finset.prod_const]
      apply prodmono
      · intro v _
        exact (hfpos v).le
      · intro v hv
        exact hmax v hv
    have hlower : (((c vmin : ℕ) : ℝ) * ω vmin) ^ s.card ≤
        finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin, ← Finset.prod_const]
      apply prodmono
      · intro v _
        exact (hfpos vmin).le
      · intro v hv
        exact hmin v hv
    refine ⟨⟨vmax, hvmax, hmax, hupper, ?_⟩,
      ⟨vmin, hvmin, hmin, hlower, ?_⟩, ⟨vc, hvc, hcmax, ?_, ?_⟩⟩
    · calc Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v))
          ≤ Real.log ((((c vmax : ℕ) : ℝ) * ω vmax) ^ s.card) :=
            Real.log_le_log hpos hupper
        _ = (s.card : ℝ) * Real.log (((c vmax : ℕ) : ℝ) * ω vmax) :=
            Real.log_pow _ _
    · calc (s.card : ℝ) * Real.log (((c vmin : ℕ) : ℝ) * ω vmin)
          = Real.log ((((c vmin : ℕ) : ℝ) * ω vmin) ^ s.card) :=
            (Real.log_pow _ _).symm
        _ ≤ Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) :=
            Real.log_le_log (pow_pos (hfpos vmin) _) hlower
    · rw [hfinNat, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun v hv => hcmax v hv)
    · rw [hfinNat]
      exact Finset.single_le_prod (fun v _ => hcge v) hvc
  exact key _ hge hone
