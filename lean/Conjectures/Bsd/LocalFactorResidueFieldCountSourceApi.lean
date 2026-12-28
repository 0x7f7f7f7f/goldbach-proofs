import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.LocalFactorResidueFieldCountSourceApi : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) [∀ v, Fintype (IsLocalRing.ResidueField (R v))] (s t : Finset ι) (B : ι → ℝ) (ω : ι → ℝ) (h : ι → ℝ → ℝ), (∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, ∀ C ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ D ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ P ∈ C, ∀ Q ∈ D, red P = red Q → C = D) → (∀ v, ∃ g : ((W v).map (IsLocalRing.residue (R v))).toProjective.Point → ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit), Function.Injective g) → (∀ v, ∃ Q : ((W v).baseChange (F v)).toProjective.Point, Q ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, ω v = ∫ x in (0 : ℝ)..1, (1 + |h v x|)) → (∀ v, Continuous (h v)) → (∀ v, 0 ≤ B v) → (∀ v, (∫ x in (0 : ℝ)..1, |h v x|) ≤ B v) → (∀ v ∈ t, B v = 0) → (∀ v, v ∉ s → B v = 0) → (∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, Function.Injective f) ∧ (∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → Fin (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1), Function.Injective f) ∧ (∀ v, Finite (((W v).map (IsLocalRing.residue (R v))).toProjective.Point)) ∧ (∀ v, Nonempty (((W v).map (IsLocalRing.residue (R v))).toProjective.Point)) ∧ (∀ v, Finite (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ (∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1)) ∧ (∀ v, Nat.card (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1)) ∧ (∀ v, 0 < ω v) ∧ (∀ v, 1 ≤ ω v) ∧ (∀ v ∈ t, ω v = 1) ∧ (∀ v, v ∉ s → ω v = 1) ∧ (∀ v, ω v ≤ 1 + B v) ∧ (∀ v, Real.log (ω v) ≤ B v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ≤ ∏ v ∈ s \ t, ((((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + B v)) ∧ Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) ≤ (∑ v ∈ s \ t, Real.log ((((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + B v))) ∧ finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + B v) ∧ Real.log (finprod (fun v => ω v)) ≤ (∑ v ∈ s \ t, B v)) := by
  -- Adapted from LocalFactorResiduePointSourceApi
  intro ι _ R _ _ _ F _ _ _ W _ s t B ω h hred hg hQ hcone _ht hct hωdef hh hBnn hL1 hBt hBout
  classical
  let N := fun v => Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1
  have hfres : ∀ v, Finite (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := by
    intro v
    obtain ⟨g,hg'⟩ := hg v
    exact Finite.of_injective g hg'
  letI : ∀ v, Fintype (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := fun v => @Fintype.ofFinite _ (hfres v)
  have hcard : ∀ v, Fintype.card (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) ≤ N v := by
    intro v
    obtain ⟨g,hg'⟩ := hg v
    simpa [N, Fintype.card_sum, Fintype.card_prod, sq] using Fintype.card_le_of_injective g hg'
  have hres : ∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → (((W v).map (IsLocalRing.residue (R v))).toProjective.Point), Function.Injective f := by
    intro v
    obtain ⟨red,hr⟩ := hred v
    have hp : ∀ C : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∃ x, x ∈ C.val := by
      rintro ⟨C,P,rfl⟩
      obtain ⟨Q,hq⟩ := hQ v
      exact ⟨P + Q, Q, hq, rfl⟩
    choose a ha using hp
    refine ⟨fun C => red (a C), ?_⟩
    intro C D he
    exact Subtype.ext (hr _ C.property _ D.property _ (ha C) _ (ha D) he)
  have hnres : ∀ v, Nonempty (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := by
    intro v
    obtain ⟨red,_⟩ := hred v
    obtain ⟨Q,_⟩ := hQ v
    exact ⟨red Q⟩
  have hinj : ∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → Fin (N v), Function.Injective f := by
    intro v
    obtain ⟨f, hf⟩ := hres v
    refine ⟨fun x => Fin.castLE (hcard v) ((Fintype.equivFin (((W v).map (IsLocalRing.residue (R v))).toProjective.Point)) (f x)), ?_⟩
    intro x y hxy
    apply hf
    apply (Fintype.equivFin (((W v).map (IsLocalRing.residue (R v))).toProjective.Point)).injective
    apply Fin.ext
    have hv := congrArg Fin.val hxy
    simpa using hv
  have hpoint : ∀ v, Nonempty ((W v).baseChange (F v)).toProjective.Point := by
    intro v
    obtain ⟨Q, _⟩ := hQ v
    exact ⟨Q⟩
  have hfinite : ∀ v, Finite (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    exact Finite.of_injective f hf
  have hcN : ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ N v := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    have hle := Nat.card_le_card_of_injective f hf
    have hfc : Nat.card (Fin (N v)) = N v := by simp
    rwa [hfc] at hle
  have hrescard : ∀ v, Nat.card (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) ≤ N v := by
    intro v
    rw [Nat.card_eq_fintype_card]
    exact hcard v
  have hcge : ∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    haveI := hfinite v
    obtain ⟨Q, _⟩ := hQ v
    haveI : Nonempty ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) :=
      ⟨⟨Set.image (Q + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}, Q, rfl⟩⟩
    have hpos := Nat.card_pos (α := ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}))
    omega
  have hconst : (∫ x in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
    simp [intervalIntegral.integral_const]
  have hωge : ∀ v, 1 ≤ ω v := by
    intro v
    have hmono : (∫ x in (0 : ℝ)..1, (1 : ℝ)) ≤ ∫ x in (0 : ℝ)..1, (1 + |h v x|) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((continuous_const.add (hh v).abs).intervalIntegrable 0 1)
        (fun x _ => by have h2 := abs_nonneg (h v x); linarith)
    rw [hconst] at hmono
    rw [hωdef v]
    exact hmono
  have hωpos : ∀ v, 0 < ω v := fun v => zero_lt_one.trans_le (hωge v)
  have hexcess : ∀ v, ω v - 1 = ∫ x in (0 : ℝ)..1, |h v x| := by
    intro v
    rw [hωdef v, intervalIntegral.integral_add intervalIntegrable_const
      ((hh v).abs.intervalIntegrable 0 1)]
    simp [intervalIntegral.integral_const]
  have hωle : ∀ v, ω v ≤ 1 + B v := by
    intro v
    have h1 := hexcess v
    have h2 := hL1 v
    linarith
  have hωone : ∀ v, B v = 0 → ω v = 1 := by
    intro v hv
    have h1 := hexcess v
    have h2 := hL1 v
    have h3 := hωge v
    rw [hv] at h2
    linarith
  have hωt : ∀ v ∈ t, ω v = 1 := fun v hv => hωone v (hBt v hv)
  have hωout : ∀ v, v ∉ s → ω v = 1 := fun v hv => hωone v (hBout v hv)
  have hlogB : ∀ v, Real.log (ω v) ≤ B v := by
    intro v
    have h1 := Real.log_le_sub_one_of_pos (hωpos v)
    have h2 := hexcess v
    have h3 := hL1 v
    linarith
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, c v ≤ N v) →
      (∀ v, v ∉ s → c v = 1) → (∀ v ∈ t, c v = 1) →
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) = ∏ v ∈ s \ t, ((c v : ℕ) : ℝ) * ω v ∧
      finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧
      (1 : ℝ) ≤ finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      (1 : ℝ) ≤ finprod (fun v => ω v) ∧
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤ ∏ v ∈ s \ t, ((N v : ℝ) * (1 + B v)) ∧
      Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, Real.log ((N v : ℝ) * (1 + B v))) ∧
      finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + B v) ∧
      Real.log (finprod (fun v => ω v)) ≤ (∑ v ∈ s \ t, B v) := by
    intro c hcge' hcN' hcone' hct'
    have hc1r : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) := fun v => by exact_mod_cast hcge' v
    have hfge : ∀ v, (1 : ℝ) ≤ ((c v : ℕ) : ℝ) * ω v := by
      intro v
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((c v : ℕ) : ℝ) * ω v :=
          mul_le_mul (hc1r v) (hωge v) zero_le_one (zero_le_one.trans (hc1r v))
    have hfpos : ∀ v, (0 : ℝ) < ((c v : ℕ) : ℝ) * ω v :=
      fun v => zero_lt_one.trans_le (hfge v)
    have hfle : ∀ v, ((c v : ℕ) : ℝ) * ω v ≤ (N v : ℝ) * (1 + B v) := by
      intro v
      have hcast : ((c v : ℕ) : ℝ) ≤ (N v : ℝ) := by exact_mod_cast hcN' v
      exact mul_le_mul hcast (hωle v) (hωpos v).le
        ((zero_le_one.trans (hc1r v)).trans hcast)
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
    have hupper : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ≤
        ∏ v ∈ s \ t, ((N v : ℝ) * (1 + B v)) := by
      rw [hfin]
      have hple : ∀ u : Finset ι, (∏ v ∈ u, ((c v : ℕ) : ℝ) * ω v) ≤
          ∏ v ∈ u, ((N v : ℝ) * (1 + B v)) := by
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
      exact hple (s \ t)
    have hlogupper : Real.log (finprod (fun v => ((c v : ℕ) : ℝ) * ω v)) ≤
        (∑ v ∈ s \ t, Real.log ((N v : ℝ) * (1 + B v))) := by
      rw [hfin, Real.log_prod (fun v _ => ne_of_gt (hfpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact Real.log_le_log (hfpos v) (hfle v)
    have hωupper : finprod (fun v => ω v) ≤ ∏ v ∈ s \ t, (1 + B v) := by
      rw [hfinω]
      have hple : ∀ u : Finset ι, (∏ v ∈ u, ω v) ≤ ∏ v ∈ u, (1 + B v) := by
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
      exact hple (s \ t)
    have hlogω : Real.log (finprod (fun v => ω v)) ≤ (∑ v ∈ s \ t, B v) := by
      rw [hfinω, Real.log_prod (fun v _ => ne_of_gt (hωpos v))]
      apply Finset.sum_le_sum
      intro v _
      exact hlogB v
    exact ⟨hfin, hfinω, by rw [hfin]; exact hprodge _ hfge (s \ t),
      by rw [hfinω]; exact hprodge _ hωge (s \ t),
      hupper, hlogupper, hωupper, hlogω⟩
  obtain ⟨hfin, hfinω, hone, honeω, hupper, hlogupper, hωupper, hlogω⟩ :=
    key _ hcge hcN hcone hct
  exact ⟨hres, hinj, hfres, hnres, hfinite, hcge, hcN, hrescard, hωpos, hωge, hωt, hωout, hωle,
    hlogB, hfin, hfinω, hone, honeω, hupper, hlogupper, hωupper, hlogω⟩

