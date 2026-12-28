import Mathlib

theorem Conjectures.Bsd.LocalFactorComponentBoundSourceApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s t : Finset ι) (N : ι → ℕ) (B : ι → ℝ) (ω : ι → ℝ) (h : ι → ℝ → ℝ), (∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → Fin (N v), Function.Injective f) → (∀ v, Nonempty ((W v).baseChange (F v)).toProjective.Point) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, ω v = ∫ x in (0 : ℝ)..1, (1 + |h v x|)) → (∀ v, Continuous (h v)) → (∀ v, 0 ≤ B v) → (∀ v x, |h v x| ≤ B v) → (∀ v ∈ t, B v = 0) → (∀ v, v ∉ s → B v = 0) → (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ (∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ N v) ∧ (∀ v, 0 < ω v) ∧ (∀ v, 1 ≤ ω v) ∧ (∀ v ∈ t, ω v = 1) ∧ (∀ v, v ∉ s → ω v = 1) ∧ (∀ v, ω v ≤ 1 + B v) ∧ (∀ v, Real.log (ω v) ≤ B v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ≤ ∏ v ∈ s \ t, ((N v : ℝ) * (1 + B v)) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) ≤ (∑ v ∈ s \ t, Real.log ((N v : ℝ) * (1 + B v))) ∧ finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + B v) ∧ Real.log (finprod (fun v => ω v)) ≤ (∑ v ∈ s \ t, B v)) := by
  intro ι _ R _ _ _ F _ _ _ W s t N B ω h hinj hpoint hcone _htsub hct hωdef hhcont hBnn hbound hBt hBout
  have hcN : ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ N v := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    have hle := Nat.card_le_card_of_injective f hf
    have hfin : Nat.card (Fin (N v)) = N v := by simp
    rwa [hfin] at hle
  have hcge : ∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    haveI : Finite ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := Finite.of_injective f hf
    obtain ⟨P⟩ := hpoint v
    haveI : Nonempty ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) :=
      ⟨⟨Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}, P, rfl⟩⟩
    have hpos := Nat.card_pos (α := ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))
    omega
  have hconst : (∫ x in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
    simp [intervalIntegral.integral_const]
  have hωge : ∀ v, 1 ≤ ω v := by
    intro v
    have hmono : (∫ x in (0 : ℝ)..1, (1 : ℝ)) ≤
        ∫ x in (0 : ℝ)..1, (1 + |h v x|) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((continuous_const.add (hhcont v).abs).intervalIntegrable 0 1)
        (fun x _ => by
          have h2 := abs_nonneg (h v x)
          linarith)
    rw [hconst] at hmono
    rw [hωdef v]
    exact hmono
  have hωpos : ∀ v, 0 < ω v := fun v => zero_lt_one.trans_le (hωge v)
  have hexcess : ∀ v, ω v - 1 = ∫ x in (0 : ℝ)..1, |h v x| := by
    intro v
    rw [hωdef v,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hhcont v).abs.intervalIntegrable 0 1)]
    simp [intervalIntegral.integral_const]
  have hωone_of : ∀ v, (∀ x, h v x = 0) → ω v = 1 := by
    intro v hv
    calc ω v = ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
          rw [hωdef v]
          apply intervalIntegral.integral_congr
          intro x _
          show (1 : ℝ) + |h v x| = 1
          rw [hv x]
          norm_num
      _ = 1 := hconst
  have hzero_of : ∀ v, B v = 0 → ∀ x, h v x = 0 := by
    intro v hv x
    have h1 := hbound v x
    rw [hv] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg (h v x)))
  have hωt : ∀ v ∈ t, ω v = 1 := fun v hv => hωone_of v (hzero_of v (hBt v hv))
  have hωout : ∀ v, v ∉ s → ω v = 1 :=
    fun v hv => hωone_of v (hzero_of v (hBout v hv))
  have hωle : ∀ v, ω v ≤ 1 + B v := by
    intro v
    rw [hωdef v]
    have hmono : (∫ x in (0 : ℝ)..1, (1 + |h v x|)) ≤
        ∫ x in (0 : ℝ)..1, (1 + B v) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.add (hhcont v).abs).intervalIntegrable 0 1)
        intervalIntegrable_const
        (fun x _ => by
          have h2 := hbound v x
          linarith)
    have hconstB : (∫ x in (0 : ℝ)..1, (1 + B v)) = 1 + B v := by
      simp [intervalIntegral.integral_const]
    rw [hconstB] at hmono
    exact hmono
  have hexcessle : ∀ v, ω v - 1 ≤ B v := fun v => by
    have h2 := hωle v
    linarith
  have hlogleB : ∀ v, Real.log (ω v) ≤ B v := fun v =>
    (Real.log_le_sub_one_of_pos (hωpos v)).trans (hexcessle v)
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, c v ≤ N v) →
      (∀ v, v ∉ s → c v = 1) → (∀ v ∈ t, c v = 1) →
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
      (0 : ℝ) ≤ (∑ v ∈ s \ t, Real.log (ω v)) ∧
      Real.log (finprod (fun v => ω v)) ≤
        (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |h v x|) ∧
      (∑ v ∈ s \ t, (ω v - 1)) =
        (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |h v x|) ∧
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤
        ∏ v ∈ s \ t, ((N v : ℝ) * (1 + B v)) ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, Real.log ((N v : ℝ) * (1 + B v))) ∧
      finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + B v) ∧
      Real.log (finprod (fun v => ω v)) ≤ (∑ v ∈ s \ t, B v) ∧
      (∑ v ∈ s \ t, (ω v - 1)) ≤ (∑ v ∈ s \ t, B v) := by
    intro c hcge' hcN' hcone' hct'
    have hcge1 : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) := by
      intro v
      exact_mod_cast hcge' v
    have hfge1 : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v := by
      intro v
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((c v : ℕ) : ℝ) * ω v :=
          mul_le_mul (hcge1 v) (hωge v) zero_le_one (zero_le_one.trans (hcge1 v))
    have hfpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) * ω v :=
      fun v => zero_lt_one.trans_le (hfge1 v)
    have hfle : ∀ v, ((c v : ℕ) : ℝ) * ω v ≤ (N v : ℝ) * (1 + B v) := by
      intro v
      have hcNcast : ((c v : ℕ) : ℝ) ≤ (N v : ℝ) := by
        exact_mod_cast hcN' v
      exact mul_le_mul hcNcast (hωle v) (hωpos v).le
        (zero_le_one.trans (hcge1 v) |>.trans hcNcast)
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
      · exact hcone' v hvs
    have hf1 : ∀ v, v ∉ s \ t → ((c v : ℕ) : ℝ) * ω v = 1 := by
      intro v hv
      rw [hc1 v hv, hω1 v hv]
      norm_num
    have hfinprod : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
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
      rw [hfinprod]
      exact hprodge _ hfge1 (s \ t)
    have honeleω : (1 : ℝ) ≤ finprod (fun v => ω v) := by
      rw [hfinω]
      exact hprodge _ hωge (s \ t)
    have hlogle : Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, ((((c v : ℕ) : ℝ) * ω v) - 1)) := by
      rw [hfinprod, Real.log_prod (fun v _ => ne_of_gt (hfpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact Real.log_le_sub_one_of_pos (hfpos v)
    have hlogωnn : (0 : ℝ) ≤ (∑ v ∈ s \ t, Real.log (ω v)) := by
      apply Finset.sum_nonneg
      intro v _
      exact Real.log_nonneg (hωge v)
    have henergy : Real.log (finprod (fun v => ω v)) ≤
        (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |h v x|) := by
      rw [hfinω, Real.log_prod (fun v _ => ne_of_gt (hωpos v))]
      apply Finset.sum_le_sum
      intro v _
      calc Real.log (ω v) ≤ ω v - 1 := Real.log_le_sub_one_of_pos (hωpos v)
        _ = ∫ x in (0 : ℝ)..1, |h v x| := hexcess v
    have hexcesssum : (∑ v ∈ s \ t, (ω v - 1)) =
        (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |h v x|) := by
      apply Finset.sum_congr rfl
      intro v _
      exact hexcess v
    have hupper : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤
        ∏ v ∈ s \ t, ((N v : ℝ) * (1 + B v)) := by
      rw [hfinprod]
      have hprodle : ∀ u : Finset ι,
          (∏ v ∈ u, ((c v : ℕ) : ℝ) * ω v) ≤ ∏ v ∈ u, ((N v : ℝ) * (1 + B v)) := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          apply mul_le_mul (hfle a) ih
          · apply Finset.prod_nonneg
            intro v _
            exact (hfpos v).le
          · exact (hfpos a).le.trans (hfle a)
      exact hprodle (s \ t)
    have hlogupper : Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, Real.log ((N v : ℝ) * (1 + B v))) := by
      rw [hfinprod, Real.log_prod (fun v _ => ne_of_gt (hfpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact Real.log_le_log (hfpos v) (hfle v)
    have hωprodle : finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + B v) := by
      rw [hfinω]
      have hprodle : ∀ u : Finset ι,
          (∏ v ∈ u, ω v) ≤ ∏ v ∈ u, (1 + B v) := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          apply mul_le_mul (hωle a) ih
          · apply Finset.prod_nonneg
            intro v _
            exact (hωpos v).le
          · have h2 := hBnn a
            linarith
      exact hprodle (s \ t)
    have hlogfinωle : Real.log (finprod (fun v => ω v)) ≤
        (∑ v ∈ s \ t, B v) := by
      rw [hfinω, Real.log_prod (fun v _ => ne_of_gt (hωpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact hlogleB v
    have hexcesssumle : (∑ v ∈ s \ t, (ω v - 1)) ≤
        (∑ v ∈ s \ t, B v) := by
      apply Finset.sum_le_sum
      intro v _
      exact hexcessle v
    exact ⟨hfinprod, hsumlog, hfinω, hsumω, honele, honeleω, hlogle,
      hlogωnn, henergy, hexcesssum, hupper, hlogupper, hωprodle,
      hlogfinωle, hexcesssumle⟩
  obtain ⟨hfinprod, _hy1, hfinω, _hy2, honele, honeleω, _hy3, _hy4,
    _hy5, _hy6, hupper, hlogupper, hωprodle, hlogfinωle, _hy7⟩ :=
    key _ hcge hcN hcone hct
  exact ⟨hcge, hcN, hωpos, hωge, hωt, hωout, hωle, hlogleB, hfinprod,
    hfinω, honele, honeleω, hupper, hlogupper, hωprodle, hlogfinωle⟩
