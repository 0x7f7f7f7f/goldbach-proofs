import Mathlib

theorem Conjectures.Bsd.TamagawaOmegaThresholdCountProductApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, 1 ≤ ω v) → (∀ v, v ∉ s → ω v = 1) → ∀ m : ℕ, 2 ≤ m → m ^ (s.filter (fun v => m ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))).card ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ ((s.filter (fun v => m ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))).card : ℝ) * Real.log (m : ℝ) ≤ Real.log ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) ∧ ((s.filter (fun v => m ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))).card : ℝ) ≤ Real.log ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) / Real.log (m : ℝ) ∧ (m : ℝ) ^ (s.filter (fun v => (m : ℝ) ≤ (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))).card ≤ finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v)) ∧ ((s.filter (fun v => (m : ℝ) ≤ (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))).card : ℝ) * Real.log (m : ℝ) ≤ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) ∧ ((s.filter (fun v => (m : ℝ) ≤ (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))).card : ℝ) ≤ Real.log (finprod (fun v => (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))) / Real.log (m : ℝ) ∧ (s.filter (fun v => m ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))).card ≤ (s.filter (fun v => (m : ℝ) ≤ (((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v))).card) := by
  intro ι _ R _ _ _ F _ _ _ W s ω hge hone hωpos hωge hωone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      ∀ m : ℕ, 2 ≤ m →
      m ^ (s.filter (fun v => m ≤ c v)).card ≤ finprod (fun v => c v) ∧
      ((s.filter (fun v => m ≤ c v)).card : ℝ) * Real.log (m : ℝ) ≤
        Real.log ((finprod (fun v => c v) : ℕ) : ℝ) ∧
      ((s.filter (fun v => m ≤ c v)).card : ℝ) ≤
        Real.log ((finprod (fun v => c v) : ℕ) : ℝ) / Real.log (m : ℝ) ∧
      (m : ℝ) ^ (s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card ≤
        finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      ((s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card : ℝ) *
          Real.log (m : ℝ) ≤
        Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ∧
      ((s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card : ℝ) ≤
        Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) / Real.log (m : ℝ) ∧
      (s.filter (fun v => m ≤ c v)).card ≤
        (s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card := by
    intro c hcge hcone m hm
    have hcpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge v
    have hcgeR : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge v
    have hfpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) * ω v :=
      fun v => mul_pos (hcpos v) (hωpos v)
    have hfge : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v := by
      intro v
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ ((c v : ℕ) : ℝ) * ω v :=
            mul_le_mul (hcgeR v) (hωge v) zero_le_one
              (zero_le_one.trans (hcgeR v))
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
    have oneleprod : ∀ (t : Finset ι) (f : ι → ℝ),
        (∀ v, v ∈ t → 1 ≤ f v) → 1 ≤ ∏ v ∈ t, f v := by
      intro t
      induction t using Finset.induction with
      | empty =>
          intro f _
          simp
      | insert a t ha ih =>
          intro f hf
          rw [Finset.prod_insert ha]
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ f a * ∏ v ∈ t, f v :=
                mul_le_mul (hf a (Finset.mem_insert_self a t))
                  (ih f (fun v hv => hf v (Finset.mem_insert_of_mem hv)))
                  zero_le_one
                  (zero_le_one.trans (hf a (Finset.mem_insert_self a t)))
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlogpos : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by linarith)
    have hA : m ^ (s.filter (fun v => m ≤ c v)).card ≤
        finprod (fun v => c v) := by
      rw [hfinNat, ← Finset.prod_const]
      refine le_trans (Finset.prod_le_prod (fun v hv => ?_))
        (Finset.prod_le_prod_of_subset_of_one_le
          (Finset.filter_subset _ s) (fun v _ _ => hcge v))
      exact (Finset.mem_filter.mp hv).2
    have hBlog : ((s.filter (fun v => m ≤ c v)).card : ℝ) *
          Real.log (m : ℝ) ≤
        Real.log ((finprod (fun v => c v) : ℕ) : ℝ) := by
      have hcast : ((m ^ (s.filter (fun v => m ≤ c v)).card : ℕ) : ℝ) ≤
          ((finprod (fun v => c v) : ℕ) : ℝ) := by exact_mod_cast hA
      rw [Nat.cast_pow] at hcast
      calc ((s.filter (fun v => m ≤ c v)).card : ℝ) * Real.log (m : ℝ)
          = Real.log ((m : ℝ) ^ (s.filter (fun v => m ≤ c v)).card) :=
            (Real.log_pow _ _).symm
        _ ≤ Real.log ((finprod (fun v => c v) : ℕ) : ℝ) :=
            Real.log_le_log (pow_pos hmpos _) hcast
    have hC : (m : ℝ) ^
          (s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card ≤
        finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin, ← Finset.prod_const]
      refine le_trans (prodmono _ _ _ (fun v _ => hmpos.le)
        (fun v hv => (Finset.mem_filter.mp hv).2)) ?_
      have hsplit := Finset.prod_sdiff (Finset.filter_subset
        (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v) s)
        (f := fun v => ((c v : ℕ) : ℝ) * ω v)
      have honele : (1 : ℝ) ≤
          ∏ v ∈ s \ s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v),
            ((c v : ℕ) : ℝ) * ω v :=
        oneleprod _ _ (fun v _ => hfge v)
      have hnonneg : (0 : ℝ) ≤
          ∏ v ∈ s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v),
            ((c v : ℕ) : ℝ) * ω v :=
        Finset.prod_nonneg (fun v _ => (hfpos v).le)
      calc ∏ v ∈ s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v),
              ((c v : ℕ) : ℝ) * ω v
          ≤ (∏ v ∈ s \ s.filter
                (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v),
                ((c v : ℕ) : ℝ) * ω v) *
              ∏ v ∈ s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v),
                ((c v : ℕ) : ℝ) * ω v :=
            le_mul_of_one_le_left hnonneg honele
        _ = ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v := hsplit
    have hDlog : ((s.filter
            (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card : ℝ) *
          Real.log (m : ℝ) ≤
        Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) := by
      calc ((s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card : ℝ) *
              Real.log (m : ℝ)
          = Real.log ((m : ℝ) ^
              (s.filter (fun v => (m : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v)).card) :=
            (Real.log_pow _ _).symm
        _ ≤ Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) :=
            Real.log_le_log (pow_pos hmpos _) hC
    refine ⟨hA, hBlog, (le_div_iff₀ hlogpos).mpr hBlog, hC, hDlog,
      (le_div_iff₀ hlogpos).mpr hDlog, ?_⟩
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    calc (m : ℝ) ≤ ((c v : ℕ) : ℝ) := by exact_mod_cast hv.2
      _ = ((c v : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((c v : ℕ) : ℝ) * ω v :=
          mul_le_mul_of_nonneg_left (hωge v) (Nat.cast_nonneg _)
  exact key _ hge hone
