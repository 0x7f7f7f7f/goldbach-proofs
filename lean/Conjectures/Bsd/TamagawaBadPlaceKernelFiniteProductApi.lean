import Mathlib

theorem Conjectures.Bsd.TamagawaBadPlaceKernelFiniteProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)), (∀ v, ¬ IsUnit (W v).Δ → ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (φ : ((W v).baseChange (F v)).toProjective.Point →+ H), ∀ k : ((W v).baseChange (F v)).toProjective.Point, φ k = 0 → ∀ Q : ((W v).baseChange (F v)).toProjective.Point, Q ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))} ↔ Q + k ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → (∀ᶠ v in Filter.cofinite, IsUnit (W v).Δ) → ∃ s : Finset ι, (∀ v, v ∉ s → IsUnit (W v).Δ) ∧ (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) ∧ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = ∏ v ∈ s, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∧ (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ 1 ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) ∧ 0 < ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) ∧ ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) ≠ 0) := by
  intro ι R _ _ _ F _ _ _ W hker hae
  have hpre : (∀ (ι : Type) (G : ι → Type) [∀ v, AddCommGroup (G v)] (H : ι → Type) [∀ v, AddCommGroup (H v)] [∀ v, Finite (H v)] (φ : ∀ v, G v →+ H v) (T : ∀ v, Set (H v)), ∀ v, Finite ↥(Set.range fun P : G v => Set.image (P + ·) ((φ v) ⁻¹' (T v))) ∧ Nat.card (Set.range fun P : G v => Set.image (P + ·) ((φ v) ⁻¹' (T v))) ≤ Nat.card (H v)) := by
    intro ι G _ H _ _ φ T v
    have key : ∀ P : G v, Set.image (P + ·) ((φ v) ⁻¹' (T v)) =
        (φ v) ⁻¹' (Set.image ((φ v) P + ·) (T v)) := by
      intro P
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(φ v) s, hs, by rw [map_add]⟩
      · rintro ⟨t, ht, htx⟩
        refine ⟨x - P, ?_, by abel⟩
        show (φ v) (x - P) ∈ T v
        rw [map_sub]
        have h : t = (φ v) x - (φ v) P := by
          rw [← htx]
          exact (add_sub_cancel_left ((φ v) P) t).symm
        rw [← h]
        exact ht
    have hsub : (Set.range fun P : G v => Set.image (P + ·) ((φ v) ⁻¹' (T v))) ⊆
        Set.range fun h : H v => (φ v) ⁻¹' (Set.image (h + ·) (T v)) := by
      rintro _ ⟨P, rfl⟩
      exact ⟨(φ v) P, (key P).symm⟩
    have hfinH : (Set.range fun h : H v =>
        (φ v) ⁻¹' (Set.image (h + ·) (T v))).Finite :=
      Set.toFinite _
    have hfin : (Set.range fun P : G v =>
        Set.image (P + ·) ((φ v) ⁻¹' (T v))).Finite :=
      hfinH.subset hsub
    refine ⟨hfin.to_subtype, ?_⟩
    haveI := hfin.fintype
    haveI := hfinH.fintype
    haveI := Fintype.ofFinite (H v)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc Fintype.card ↥(Set.range fun P : G v =>
            Set.image (P + ·) ((φ v) ⁻¹' (T v)))
        ≤ Fintype.card ↥(Set.range fun h : H v =>
            (φ v) ⁻¹' (Set.image (h + ·) (T v))) := by
          apply Fintype.card_le_of_injective
            (fun x => ⟨x.1, hsub x.2⟩)
          intro a b hab
          exact Subtype.ext (Subtype.mk.injEq .. |>.mp hab)
      _ ≤ Fintype.card (H v) := by
          apply Fintype.card_le_of_surjective
            (fun h : H v => ⟨(φ v) ⁻¹' (Set.image (h + ·) (T v)), ⟨h, rfl⟩⟩)
          rintro ⟨y, hy⟩
          obtain ⟨h, rfl⟩ := hy
          exact ⟨h, rfl⟩
  have hfin : ∀ v, ¬ IsUnit (W v).Δ → Finite ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v hv
    obtain ⟨H, hHg, hHf, φ, hkinv⟩ := hker v hv
    letI := hHg
    letI := hHf
    have hgood : {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))} = φ ⁻¹' (φ '' {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
      ext Q
      constructor
      · intro hQ
        exact ⟨Q, hQ, rfl⟩
      · rintro ⟨Q0, hQ0, hφ⟩
        have hk : φ (Q - Q0) = 0 := by
          rw [map_sub, ← hφ, sub_self]
        have h := (hkinv (Q - Q0) hk Q0).mp hQ0
        have he : Q0 + (Q - Q0) = Q := by abel
        rwa [he] at h
    rw [hgood]
    exact (hpre PUnit (fun _ => ((W v).baseChange (F v)).toProjective.Point) (fun _ => H) (fun _ => φ) (fun _ => φ '' {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) PUnit.unit).1
  have hfactor : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R), IsUnit W.Δ → Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) {Q : (W.baseChange F).toProjective.Point | ∃ q : Fin 3 → R, Q.point = ⟦fun i => algebraMap R F (q i)⟧ ∧ (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}) = 1 := by
    intro R _ _ _ F _ _ _ W hΔ
    have hgood : ∀ q : Fin 3 → R, (∃ i, IsUnit (q i)) →
        (W.map (IsLocalRing.residue R)).toProjective.Equation
          (fun i => IsLocalRing.residue R (q i)) →
        (W.map (IsLocalRing.residue R)).toProjective.Nonsingular
          (fun i => IsLocalRing.residue R (q i)) := by
      intro q hq heq
      set V := W.map (IsLocalRing.residue R) with hV
      set P : Fin 3 → IsLocalRing.ResidueField R :=
        fun i => IsLocalRing.residue R (q i) with hP
      have hΔk : V.Δ ≠ 0 := by
        have h := hΔ.map (IsLocalRing.residue R)
        rw [← WeierstrassCurve.map_Δ] at h
        exact h.ne_zero
      obtain ⟨i, hi⟩ := hq
      have hPi : P i ≠ 0 := by
        have h : IsLocalRing.residue R (q i) ≠ 0 :=
          (IsLocalRing.residue_ne_zero_iff_isUnit (q i)).mpr hi
        exact h
      by_cases hz : P 2 ≠ 0
      · have heq' : V.toProjective.Equation P := heq
        have haff : WeierstrassCurve.Affine.Equation V (P 0 / P 2) (P 1 / P 2) := by
          rw [WeierstrassCurve.Projective.equation_iff] at heq'
          have heq2 : P 1 ^ 2 * P 2 + V.a₁ * P 0 * P 1 * P 2 +
              V.a₃ * P 1 * P 2 ^ 2 -
              (P 0 ^ 3 + V.a₂ * P 0 ^ 2 * P 2 + V.a₄ * P 0 * P 2 ^ 2 +
                V.a₆ * P 2 ^ 3) = 0 := heq'
          rw [WeierstrassCurve.Affine.equation_iff']
          field_simp [hz]
          linear_combination heq2
        have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔk).mp haff
        exact (WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz).mpr hns
      · push_neg at hz
        have heq' : V.toProjective.Equation P := heq
        rw [WeierstrassCurve.Projective.equation_iff] at heq'
        rw [hz] at heq'
        have hP0 : P 0 = 0 := by
          have h : P 0 ^ 3 = 0 := by linear_combination -heq'
          by_contra hne
          exact pow_ne_zero 3 hne h
        have hP1 : P 1 ≠ 0 := by
          fin_cases i
          · exact absurd hPi (by simpa using hP0)
          · exact hPi
          · exact absurd hPi (by simpa using hz)
        rw [WeierstrassCurve.Projective.nonsingular_iff]
        refine ⟨heq, Or.inr (Or.inr ?_)⟩
        rw [hP0, hz]
        simp [hP1]
    have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
    have hmapne : ∀ {x : R}, x ≠ 0 → algebraMap R F x ≠ 0 := by
      intro x hx h
      exact hx (hinj (by rw [h, map_zero]))
    have hU : {Q : (W.baseChange F).toProjective.Point | ∃ q : Fin 3 → R,
        Q.point = ⟦fun i => algebraMap R F (q i)⟧ ∧
          (W.map (IsLocalRing.residue R)).toProjective.Nonsingular
            (fun i => IsLocalRing.residue R (q i))} = Set.univ := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨v, hv⟩ := Quotient.exists_rep Q.point
      have hns : (W.baseChange F).toProjective.Nonsingular v := by
        have h := Q.nonsingular
        rw [← hv] at h
        exact h
      have hv0 : v ≠ 0 := by
        rintro rfl
        obtain ⟨-, h⟩ := hns
        simp [WeierstrassCurve.Projective.polynomialX,
          WeierstrassCurve.Projective.polynomialY,
          WeierstrassCurve.Projective.polynomialZ,
          WeierstrassCurve.Projective.polynomial] at h
      have hsurj : ∀ i, ∃ (a : R) (b : nonZeroDivisors R),
          v i * algebraMap R F (b : R) = algebraMap R F a := by
        intro i
        obtain ⟨x, hx⟩ := IsLocalization.surj (nonZeroDivisors R) (v i)
        exact ⟨x.1, x.2, hx⟩
      choose a0 b hb using hsurj
      set B : R := ∏ j, (b j : R) with hBdef
      set a : Fin 3 → R := fun i => a0 i * ∏ j ∈ Finset.univ.erase i, (b j : R) with hadef
      have hBne : B ≠ 0 := by
        rw [hBdef]
        exact Finset.prod_ne_zero_iff.mpr
          (fun j _ => nonZeroDivisors.ne_zero (b j).2)
      have ha : ∀ i, algebraMap R F B * v i = algebraMap R F (a i) := by
        intro i
        have hprod : B = (b i : R) * ∏ j ∈ Finset.univ.erase i, (b j : R) :=
          (Finset.mul_prod_erase Finset.univ (fun j => (b j : R))
            (Finset.mem_univ i)).symm
        rw [hprod]
        simp only [map_mul, hadef]
        linear_combination
          (algebraMap R F (∏ j ∈ Finset.univ.erase i, (b j : R))) * hb i
      have ha0 : a ≠ 0 := by
        intro ha0
        apply hv0
        funext i
        have hi := ha i
        rw [ha0] at hi
        simp only [Pi.zero_apply, map_zero] at hi
        exact (mul_eq_zero.mp hi).resolve_left (hmapne hBne)
      haveI : (Ideal.span (Set.range a)).IsPrincipal :=
        IsPrincipalIdealRing.principal _
      set d := Submodule.IsPrincipal.generator (Ideal.span (Set.range a)) with hddef
      have hdspan : Ideal.span {d} = Ideal.span (Set.range a) :=
        Submodule.IsPrincipal.span_singleton_generator _
      have hdne : d ≠ 0 := by
        intro hd
        apply ha0
        funext i
        have hai : a i ∈ Ideal.span (Set.range a) :=
          Ideal.subset_span ⟨i, rfl⟩
        rw [← hdspan, hd] at hai
        simpa using hai
      have hdvd : ∀ i, d ∣ a i := by
        intro i
        have hai : a i ∈ Ideal.span (Set.range a) :=
          Ideal.subset_span ⟨i, rfl⟩
        rw [← hdspan] at hai
        exact Ideal.mem_span_singleton.mp hai
      choose q hq using hdvd
      have hqunit : ∃ i, IsUnit (q i) := by
        by_contra h
        push_neg at h
        have hdmem : d ∈ Ideal.span (Set.range a) := by
          rw [← hdspan]
          exact Ideal.mem_span_singleton_self d
        rw [Ideal.mem_span_range_iff_exists_fun] at hdmem
        obtain ⟨c, hc⟩ := hdmem
        have h1 : (1 : R) = ∑ i, c i * q i := by
          apply mul_left_cancel₀ hdne
          calc d * 1 = ∑ i, c i * a i := by rw [mul_one, ← hc]
            _ = d * ∑ i, c i * q i := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                rw [hq i]
                ring
        have hmem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          rw [h1]
          apply Ideal.sum_mem
          intro i _
          apply Ideal.mul_mem_left
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact h i
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
      have heqv : (W.baseChange F).toProjective.Equation v := hns.1
      rw [WeierstrassCurve.Projective.equation_iff] at heqv
      have heqv2 : (v 1) ^ 2 * v 2 +
          algebraMap R F W.a₁ * v 0 * v 1 * v 2 +
          algebraMap R F W.a₃ * v 1 * v 2 ^ 2 -
          ((v 0) ^ 3 + algebraMap R F W.a₂ * (v 0) ^ 2 * v 2 +
            algebraMap R F W.a₄ * v 0 * v 2 ^ 2 +
            algebraMap R F W.a₆ * v 2 ^ 3) = 0 := heqv
      have heqa : (a 1) ^ 2 * a 2 + W.a₁ * a 0 * a 1 * a 2 +
          W.a₃ * a 1 * a 2 ^ 2 -
          ((a 0) ^ 3 + W.a₂ * (a 0) ^ 2 * a 2 + W.a₄ * a 0 * a 2 ^ 2 +
            W.a₆ * a 2 ^ 3) = 0 := by
        apply hinj
        rw [map_zero]
        simp only [map_sub, map_add, map_mul, map_pow]
        rw [← ha 0, ← ha 1, ← ha 2]
        linear_combination (algebraMap R F B) ^ 3 * heqv2
      rw [hq 0, hq 1, hq 2] at heqa
      have heqq : (q 1) ^ 2 * q 2 + W.a₁ * q 0 * q 1 * q 2 +
          W.a₃ * q 1 * q 2 ^ 2 -
          ((q 0) ^ 3 + W.a₂ * (q 0) ^ 2 * q 2 + W.a₄ * q 0 * q 2 ^ 2 +
            W.a₆ * q 2 ^ 3) = 0 := by
        have hd3 : d ^ 3 * ((q 1) ^ 2 * q 2 + W.a₁ * q 0 * q 1 * q 2 +
            W.a₃ * q 1 * q 2 ^ 2 -
            ((q 0) ^ 3 + W.a₂ * (q 0) ^ 2 * q 2 + W.a₄ * q 0 * q 2 ^ 2 +
              W.a₆ * q 2 ^ 3)) = 0 := by
          linear_combination heqa
        exact (mul_eq_zero.mp hd3).resolve_left (pow_ne_zero 3 hdne)
      have heqres : (W.map (IsLocalRing.residue R)).toProjective.Equation
          (fun i => IsLocalRing.residue R (q i)) := by
        have h := congrArg (IsLocalRing.residue R) heqq
        rw [map_zero] at h
        simp only [map_sub, map_add, map_mul, map_pow] at h
        have h2 : (IsLocalRing.residue R (q 1)) ^ 2 *
              IsLocalRing.residue R (q 2) +
            IsLocalRing.residue R W.a₁ * IsLocalRing.residue R (q 0) *
              IsLocalRing.residue R (q 1) * IsLocalRing.residue R (q 2) +
            IsLocalRing.residue R W.a₃ * IsLocalRing.residue R (q 1) *
              (IsLocalRing.residue R (q 2)) ^ 2 -
            ((IsLocalRing.residue R (q 0)) ^ 3 +
              IsLocalRing.residue R W.a₂ * (IsLocalRing.residue R (q 0)) ^ 2 *
                IsLocalRing.residue R (q 2) +
              IsLocalRing.residue R W.a₄ * IsLocalRing.residue R (q 0) *
                (IsLocalRing.residue R (q 2)) ^ 2 +
              IsLocalRing.residue R W.a₆ *
                (IsLocalRing.residue R (q 2)) ^ 3) = 0 := h
        rw [WeierstrassCurve.Projective.equation_iff]
        exact h2
      refine ⟨q, ?_, hgood q hqunit heqres⟩
      rw [← hv]
      apply Quotient.eq.mpr
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨Units.mk0 (algebraMap R F d / algebraMap R F B)
        (div_ne_zero (hmapne hdne) (hmapne hBne)), ?_⟩
      funext i
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff (hmapne hBne)]
      have hi := ha i
      rw [hq i] at hi
      simp only [map_mul] at hi
      linear_combination -hi
    rw [hU]
    have hfun : (fun P : (W.baseChange F).toProjective.Point =>
        Set.image (P + ·) Set.univ) = fun _ => Set.univ := by
      funext P
      ext x
      constructor
      · intro _
        exact Set.mem_univ x
      · intro _
        exact ⟨-P + x, Set.mem_univ _, by show P + (-P + x) = x; rw [← add_assoc]; simp⟩
    rw [hfun, Set.range_const]
    simp
  have hone : ∀ᶠ v in Filter.cofinite, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1 := by
    filter_upwards [hae] with v hv
    exact hfactor (R v) (F v) (W v) hv
  have hge : ∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    by_cases hv : IsUnit (W v).Δ
    · rw [hfactor (R v) (F v) (W v) hv]
    haveI := hfin v hv
    haveI : Nonempty ↥(Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) :=
      ⟨⟨Set.image ((0 : ((W v).baseChange (F v)).toProjective.Point) + ·)
        {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → R v,
          Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧
          ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular
            (fun i => IsLocalRing.residue (R v) (q i))}, ⟨0, rfl⟩⟩⟩
    exact Nat.card_pos
  have hbad : {v : ι | ¬ IsUnit (W v).Δ}.Finite :=
    Filter.eventually_cofinite.mp hae
  have houtside : ∀ v, v ∉ hbad.toFinset → IsUnit (W v).Δ := by
    intro v hv
    by_contra hnu
    exact hv (by simpa using hnu)
  have honeout : ∀ v, v ∉ hbad.toFinset → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1 := by
    intro v hv
    exact hfactor (R v) (F v) (W v) (houtside v hv)
  have hprod : finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) = ∏ v ∈ hbad.toFinset, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hns
    exact hv (honeout v hns)
  have h1 : 1 ≤ finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) := by
    rw [hprod]
    exact Finset.one_le_prod (fun v _ => hge v)
  have hpos : 0 < ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one h1
  exact ⟨hbad.toFinset, houtside, honeout, hprod, hge, h1, hpos, ne_of_gt hpos⟩
