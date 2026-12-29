import Mathlib

theorem Conjectures.Bsd.TwoexpfortyfourthTwoexpfortythirdxcessExptwoexpfortythird :
    ∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) [∀ v, Fintype (IsLocalRing.ResidueField (R v))] (s t : Finset ι) (A D : ι → ℝ) (ω : ι → ℝ) (h : ι → ℝ → ℝ), (∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, ∀ C ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ D ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ P ∈ C, ∀ Q ∈ D, red P = red Q → C = D) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, ω v = ∫ x in (0 : ℝ)..1, (1 + |h v x|)) → (∀ v, Continuous (h v)) → (∀ v, 0 ≤ A v ∧ 0 < D v) → (∀ v, ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x : ℝ, -A v ≤ u x ∧ u x ≤ A v) ∧ ∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y / D v) → (∀ v, v ∈ t ∨ v ∉ s → A v = 0) → (∀ v, (0 : ((W v).baseChange (F v)).toProjective.Point) ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∧ (∀ v, ∃ red : (Fin 3 → R v) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, (∀ q : Fin 3 → R v, ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) → (red q).point = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red ![0, 1, 0] = 0) ∧ (∀ v, ∀ P : ((W v).baseChange (F v)).toProjective.Point, ∃ q : Fin 3 → R v, (∃ i, IsUnit (q i)) ∧ P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧) ∧ (∀ v, ∀ q q' : Fin 3 → R v, (∃ i, IsUnit (q i)) → (∃ i, IsUnit (q' i)) → (⟦fun i => algebraMap (R v) (F v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (F v)) = ⟦fun i => algebraMap (R v) (F v) (q' i)⟧ → ∃ u : R v, IsUnit u ∧ ∀ i, q' i = u * q i) ∧ (∀ v, ∀ q q' : Fin 3 → R v, (∃ i, IsUnit (q i)) → (∃ i, IsUnit (q' i)) → (⟦fun i => algebraMap (R v) (F v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (F v)) = ⟦fun i => algebraMap (R v) (F v) (q' i)⟧ → (⟦fun i => IsLocalRing.residue (R v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v))) = ⟦fun i => IsLocalRing.residue (R v) (q' i)⟧) ∧ (∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)), (∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red 0 = ⟦![0, 1, 0]⟧ ∧ (∀ P : ((W v).baseChange (F v)).toProjective.Point, (∃ q : Fin 3 → R v, P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))) → ∃ r : Fin 3 → IsLocalRing.ResidueField (R v), red P = ⟦r⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular r) ∧ ∀ red' : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)), (∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red' P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) → red' = red) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (∃ a d : ι → ℝ, ∃ u : ι → ℝ → ℝ, (∀ v, Continuous (u v) ∧ (∀ x : ℝ, -a v ≤ u v x ∧ u v x ≤ a v) ∧ (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u v y / d v) ∧ 0 ≤ a v ∧ a v ≤ A v ∧ d v = D v ∧ (∀ x : ℝ, HasStrictDerivAt (h v) (u v x / d v) x) ∧ ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| ∧ ω v ≤ 1 + a v / d v / 2 ∧ (a v = 0 ↔ ∀ x : ℝ, h v x = 0) ∧ (A v = 0 → a v = 0) ∧ 0 < d v ∧ 1 ≤ ω v ∧ Real.log (ω v) ≤ a v / d v / 2 ∧ (a v = 0 → ω v = 1) ∧ a v / d v ≤ A v / D v ∧ ω v ≤ 1 + A v / D v / 2 ∧ Real.log (ω v) ≤ A v / D v / 2) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ Real.log (finprod (fun v => ω v)) = ∑ v ∈ s \ t, Real.log (ω v) ∧ (∑ v ∈ s \ t, Real.log (ω v)) ≤ ∑ v ∈ s \ t, A v / D v / 2 ∧ Real.log (finprod (fun v => ω v)) ≤ ∑ v ∈ s \ t, A v / D v / 2 ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ≤ (∏ v ∈ s \ t, (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ)) * Real.exp (∑ v ∈ s \ t, A v / D v / 2) ∧ (∑ v ∈ s \ t, (ω v - 1) * D v) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, Real.log (ω v) * D v) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |D v * h v x|) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, Real.log (ω v) / 8796093022208) ≤ ∑ v ∈ s \ t, A v / D v / 17592186044416 ∧ (∑ v ∈ s \ t, 8796093022208 * (ω v - 1)) ≤ ∑ v ∈ s \ t, 4398046511104 * (A v / D v) ∧ (finprod (fun v => ω v)) ^ 8796093022208 ≤ Real.exp (∑ v ∈ s \ t, 4398046511104 * (A v / D v))) := by
  intro ι _ R _ _ _ F _ _ _ W _ s t A D ω h hred hcout _hts hct hω hcont hAD hdens0 hAzero
  have hA0 : ∀ v, 0 ≤ A v := fun v => (hAD v).1
  have hDpos : ∀ v, 0 < D v := fun v => (hAD v).2
  have hLt : ∀ v ∈ t, A v = 0 := fun v hv => hAzero v (Or.inl hv)
  have hLout : ∀ v, v ∉ s → A v = 0 := fun v hv => hAzero v (Or.inr hv)
  have hdens : ∀ v, ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x : ℝ, |u x| ≤ A v / D v) ∧ ∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y := by
    intro v
    obtain ⟨u, hucont, hubound, huh⟩ := hdens0 v
    refine ⟨fun x => u x / D v, hucont.div_const _, ?_, fun x => huh x⟩
    intro x
    rw [abs_div, abs_of_pos (hDpos v)]
    calc |u x| / D v = |u x| * (D v)⁻¹ := div_eq_mul_inv _ _
      _ ≤ A v * (D v)⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_le.mpr (hubound x)) (le_of_lt (inv_pos.mpr (hDpos v)))
      _ = A v / D v := (div_eq_mul_inv _ _).symm
  have hcoord : ∀ v, ∃ g : ((W v).map (IsLocalRing.residue (R v))).toProjective.Point → ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit), Function.Injective g := by
    intro v
    classical
    refine ⟨fun P => match WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective P with
      | .zero => Sum.inr ()
      | .some x y _ => Sum.inl (x, y), ?_⟩
    intro P Q h
    apply EquivLike.injective (WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective)
    cases hP : WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective P <;>
      cases hQ : WeierstrassCurve.Projective.Point.toAffineAddEquiv ((W v).map (IsLocalRing.residue (R v))).toProjective Q <;>
      simp only [hP, hQ] at h
    · rfl
    · cases h
    · cases h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl.inj h)
      subst h1
      subst h2
      rfl
  have hredcoord : ∀ v, ∃ red : (Fin 3 → R v) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, (∀ q : Fin 3 → R v, ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) → (red q).point = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red ![0, 1, 0] = 0 := by
    intro v
    classical
    refine ⟨fun q => if h : ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) then ⟨(WeierstrassCurve.Projective.nonsingularLift_iff _).mpr h⟩ else 0, ?_, ?_⟩
    · intro q hq
      dsimp only
      split
      · rfl
      · rename_i h
        exact absurd hq h
    · have hns : ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)) := by
        have hcoord : (fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)) = ![0, 1, 0] := by
          funext i
          fin_cases i <;> simp
        rw [hcoord]
        exact WeierstrassCurve.Projective.nonsingular_zero
      dsimp only
      split
      · apply WeierstrassCurve.Projective.Point.ext
        show ⟦fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)⟧ = ⟦![0, 1, 0]⟧
        congr 1
        funext i
        fin_cases i <;> simp
      · rename_i h
        exact absurd hns h
  have hprim : ∀ v, ∀ P : ((W v).baseChange (F v)).toProjective.Point, ∃ q : Fin 3 → R v, (∃ i, IsUnit (q i)) ∧ P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ := by
    intro v P
    obtain ⟨x, hx⟩ := Quotient.exists_rep P.point
    have hns : ((W v).baseChange (F v)).toProjective.Nonsingular x :=
      (WeierstrassCurve.Projective.nonsingularLift_iff x).mp (hx.symm ▸ P.nonsingular)
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hns
      obtain ⟨-, hpart⟩ := hns
      simp [WeierstrassCurve.Projective.polynomialX, WeierstrassCurve.Projective.polynomialY,
        WeierstrassCurve.Projective.polynomialZ, WeierstrassCurve.Projective.polynomial] at hpart
    choose a b hb hab using fun i => IsFractionRing.div_surjective (R v) (x i)
    have hb0 : ∀ i, b i ≠ 0 := fun i => mem_nonZeroDivisors_iff_ne_zero.mp (hb i)
    have hmap0 : ∀ r : R v, r ≠ 0 → algebraMap (R v) (F v) r ≠ 0 := by
      intro r hr h
      apply hr
      apply IsFractionRing.injective (R v) (F v)
      rw [h]
      simp
    set d := ∏ i, b i with hd
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb0 i)
    set q0 : Fin 3 → R v := fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hq0
    have hq0eq : ∀ i, algebraMap (R v) (F v) (q0 i) = algebraMap (R v) (F v) d * x i := by
      intro i
      have hprod : d = b i * ∏ j ∈ Finset.univ.erase i, b j :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
      have hbi : algebraMap (R v) (F v) (b i) ≠ 0 := hmap0 (b i) (hb0 i)
      rw [← hab i, hq0]
      simp only [map_mul, map_prod]
      rw [hprod, map_mul, map_prod]
      field_simp
    have hq00 : q0 ≠ 0 := by
      intro h0
      apply hx0
      funext i
      have h1 := hq0eq i
      rw [h0] at h1
      simp only [Pi.zero_apply, map_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (hmap0 d hd0)
    obtain ⟨g, hg⟩ :=
      (IsPrincipalIdealRing.principal (Ideal.span (Set.range q0))).principal
    have hmem : ∀ i, q0 i ∈ (R v) ∙ g := by
      intro i
      rw [← hg]
      exact Ideal.subset_span ⟨i, rfl⟩
    choose q' hq' using fun i => Submodule.mem_span_singleton.mp (hmem i)
    have hq'' : ∀ i, q' i * g = q0 i := fun i => by rw [← hq' i, smul_eq_mul]
    have hg0 : g ≠ 0 := by
      intro h0
      apply hq00
      funext i
      rw [← hq' i, h0]
      simp
    have hgmem : g ∈ Ideal.span (Set.range q0) := by
      rw [hg]
      exact Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hgmem
    have hsum : ∑ i, c i * q' i = 1 := by
      apply mul_left_cancel₀ hg0
      rw [mul_one, Finset.mul_sum]
      conv_rhs => rw [← hc]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hq' i]
      simp only [smul_eq_mul]
      ring
    have hunit : ∃ i, IsUnit (q' i) := by
      by_contra hcon
      have hcon : ∀ i, ¬ IsUnit (q' i) := fun i hi => hcon ⟨i, hi⟩
      have hterm : ∀ i, c i * q' i ∈ IsLocalRing.maximalIdeal (R v) := by
        intro i
        rw [IsLocalRing.mem_maximalIdeal]
        show c i * q' i ∈ nonunits (R v)
        rw [mem_nonunits_iff]
        intro hu
        apply hcon i
        exact isUnit_of_mul_isUnit_left (x := q' i) (y := c i) (by rwa [mul_comm] at hu)
      have h1mem : (1 : R v) ∈ IsLocalRing.maximalIdeal (R v) := by
        rw [← hsum]
        exact Ideal.sum_mem _ (fun i _ => hterm i)
      exact (IsLocalRing.maximalIdeal.isMaximal (R v)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    refine ⟨q', hunit, ?_⟩
    rw [← hx]
    apply Quotient.sound
    refine ⟨Units.mk0 (algebraMap (R v) (F v) g / algebraMap (R v) (F v) d)
      (div_ne_zero (hmap0 g hg0) (hmap0 d hd0)), ?_⟩
    funext i
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0]
    rw [div_mul_eq_mul_div, div_eq_iff (hmap0 d hd0), ← map_mul,
      mul_comm g (q' i), hq'' i, hq0eq i]
    ring
  have huniq : ∀ v, ∀ q q' : Fin 3 → R v, (∃ i, IsUnit (q i)) → (∃ i, IsUnit (q' i)) → (⟦fun i => algebraMap (R v) (F v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (F v)) = ⟦fun i => algebraMap (R v) (F v) (q' i)⟧ → ∃ u : R v, IsUnit u ∧ ∀ i, q' i = u * q i := by
    intro v q q' hq hq' h
    obtain ⟨w, hw⟩ := Quotient.exact h
    obtain ⟨i0, hi0⟩ := hq
    obtain ⟨i1, hi1⟩ := hq'
    have hne : algebraMap (R v) (F v) (q i0) ≠ 0 := (IsUnit.map (algebraMap (R v) (F v)) hi0).ne_zero
    obtain ⟨u0, hu0⟩ := hi0
    set u : R v := q' i0 * ↑u0⁻¹ with hu
    have hcoordq : ∀ i, algebraMap (R v) (F v) (q' i) = ((w⁻¹ : (F v)ˣ) : F v) * algebraMap (R v) (F v) (q i) := by
      intro i
      have hi := congrFun hw i
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi
      have hwne : (w : F v) ≠ 0 := w.ne_zero
      rw [Units.val_inv_eq_inv_val, eq_inv_mul_iff_mul_eq₀ hwne]
      exact hi
    have huq0 : u * q i0 = q' i0 := by
      rw [hu, ← hu0]
      simp [mul_assoc]
    have hwu : algebraMap (R v) (F v) u = ((w⁻¹ : (F v)ˣ) : F v) := by
      apply mul_right_cancel₀ hne
      rw [← map_mul, huq0, hcoordq i0]
    have hqq : ∀ i, q' i = u * q i := by
      intro i
      apply IsFractionRing.injective (R v) (F v)
      rw [map_mul, hwu]
      exact hcoordq i
    have hunit : IsUnit u := by
      have h1 : IsUnit (u * q i1) := by
        rw [← hqq i1]
        exact hi1
      exact isUnit_of_mul_isUnit_left h1
    exact ⟨u, hunit, hqq⟩
  have hresclass : ∀ v, ∀ q q' : Fin 3 → R v, (∃ i, IsUnit (q i)) → (∃ i, IsUnit (q' i)) → (⟦fun i => algebraMap (R v) (F v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (F v)) = ⟦fun i => algebraMap (R v) (F v) (q' i)⟧ → (⟦fun i => IsLocalRing.residue (R v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v))) = ⟦fun i => IsLocalRing.residue (R v) (q' i)⟧ := by
    intro v q q' hq hq' h
    obtain ⟨u, hu, huq⟩ := huniq v q q' hq hq' h
    apply Quotient.sound
    obtain ⟨ru, hru⟩ := IsUnit.map (IsLocalRing.residue (R v)) hu
    refine ⟨ru⁻¹, ?_⟩
    funext i
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val]
    rw [huq i, map_mul, ← hru, ← mul_assoc, inv_mul_cancel₀ ru.ne_zero, one_mul]
  have htraj : ∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)), (∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red 0 = ⟦![0, 1, 0]⟧ ∧ (∀ P : ((W v).baseChange (F v)).toProjective.Point, (∃ q : Fin 3 → R v, P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))) → ∃ r : Fin 3 → IsLocalRing.ResidueField (R v), red P = ⟦r⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular r) ∧ ∀ red' : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)), (∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red' P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) → red' = red := by
    intro v
    classical
    set red : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)) :=
      fun P => ⟦fun i => IsLocalRing.residue (R v) ((Classical.choose (hprim v P)) i)⟧ with hreddef
    have hprop : ∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧ := by
      intro P q hq hP
      obtain ⟨hq0unit, hq0P⟩ := Classical.choose_spec (hprim v P)
      rw [hreddef]
      dsimp only
      exact hresclass v _ q hq0unit hq (hq0P.symm.trans hP)
    refine ⟨red, hprop, ?_, ?_, ?_⟩
    · have h0 : (0 : ((W v).baseChange (F v)).toProjective.Point).point = ⟦fun i => algebraMap (R v) (F v) (![0, 1, 0] i)⟧ := by
        have hcoord : (fun i => algebraMap (R v) (F v) (![0, 1, 0] i)) = ![0, 1, 0] := by
          funext i
          fin_cases i <;> simp
        rw [hcoord]
        rfl
      rw [hprop 0 ![0, 1, 0] ⟨1, by simp⟩ h0]
      congr 1
      funext i
      fin_cases i <;> simp
    · intro P hP
      obtain ⟨q, hPq, hns⟩ := hP
      have hne : ∃ i, IsLocalRing.residue (R v) (q i) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have hvec : (fun i => IsLocalRing.residue (R v) (q i)) = 0 := by
          funext i
          simpa using hcon i
        rw [hvec] at hns
        obtain ⟨-, hpart⟩ := hns
        simp [WeierstrassCurve.Projective.polynomialX, WeierstrassCurve.Projective.polynomialY,
          WeierstrassCurve.Projective.polynomialZ, WeierstrassCurve.Projective.polynomial] at hpart
      obtain ⟨i, hi⟩ := hne
      have hunit : ∃ i, IsUnit (q i) :=
        ⟨i, (IsLocalRing.residue_ne_zero_iff_isUnit (q i)).mp hi⟩
      exact ⟨fun i => IsLocalRing.residue (R v) (q i), hprop P q hunit hPq, hns⟩
    · intro red' hred'
      funext P
      obtain ⟨q, hq, hP⟩ := hprim v P
      rw [hred' P q hq hP, hprop P q hq hP]
  have hid : ∀ v, (0 : ((W v).baseChange (F v)).toProjective.Point) ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))} := by
    intro v
    refine ⟨![0, 1, 0], ?_, ?_⟩
    · have hcoord : (fun i => algebraMap (R v) (F v) (![0, 1, 0] i)) = ![0, 1, 0] := by
        funext i
        fin_cases i <;> simp
      rw [hcoord]
      rfl
    · have hcoord : (fun i => IsLocalRing.residue (R v) (![0, 1, 0] i)) = ![0, 1, 0] := by
        funext i
        fin_cases i <;> simp
      rw [hcoord]
      refine ⟨?_, Or.inr (Or.inr ?_)⟩
      · simp [WeierstrassCurve.Projective.Equation, WeierstrassCurve.Projective.polynomial]
      · rw [WeierstrassCurve.Projective.eval_polynomialZ]
        simp
  have hex : ∀ v, ∃ Q : ((W v).baseChange (F v)).toProjective.Point, Q ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))} :=
    fun v => ⟨0, hid v⟩
  have hcompne : ∀ v, ∀ C ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), C.Nonempty := by
    intro v C hC
    obtain ⟨P, rfl⟩ := hC
    obtain ⟨Q, hQ⟩ := hex v
    exact ⟨P + Q, Q, hQ, rfl⟩
  have hinj : ∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, Function.Injective f := by
    intro v
    obtain ⟨red, hsep⟩ := hred v
    have hrep : ∀ C : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}),
        Classical.choose (hcompne v C.1 C.2) ∈ C.1 :=
      fun C => Classical.choose_spec (hcompne v C.1 C.2)
    exact ⟨fun C => red (Classical.choose (hcompne v C.1 C.2)),
      fun C D hCD => Subtype.ext
        (hsep C.1 C.2 D.1 D.2 _ (hrep C) _ (hrep D) hCD)⟩
  have hfinRP : ∀ v, Finite (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := by
    intro v
    obtain ⟨g, hg⟩ := hcoord v
    exact Finite.of_injective g hg
  have hsumcard : ∀ v, Nat.card ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit) = (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
    intro v
    rw [Nat.card_eq_fintype_card]
    simp [pow_two]
  have hcardRP : ∀ v, Nat.card (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
    intro v
    obtain ⟨g, hg⟩ := hcoord v
    have hle := Nat.card_le_card_of_injective g hg
    rw [hsumcard v] at hle
    exact hle
  have hfinCOMP : ∀ v, Finite (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    haveI := hfinRP v
    exact Finite.of_injective f hf
  have hcardCOMP : ∀ v, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    haveI := hfinRP v
    exact le_trans (Nat.card_le_card_of_injective f hf) (hcardRP v)
  have hcard1 : ∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) := by
    intro v
    obtain ⟨Q, hQ⟩ := hex v
    haveI := hfinCOMP v
    have hne : Nonempty (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) :=
      ⟨⟨Set.image (Q + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}, Q, rfl⟩⟩
    haveI := hne
    exact Nat.card_pos
  have hneRP : ∀ v, Nonempty (((W v).map (IsLocalRing.residue (R v))).toProjective.Point) := by
    intro v
    obtain ⟨red, -⟩ := hred v
    obtain ⟨Q, -⟩ := hex v
    exact ⟨red Q⟩
  have hfinj : ∀ v, ∃ f : (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) → Fin (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1), Function.Injective f := by
    intro v
    obtain ⟨f, hf⟩ := hinj v
    obtain ⟨g, hg⟩ := hcoord v
    have hcardle : Fintype.card ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit) ≤ (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
      have heq : Fintype.card ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit) = (Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) := by
        simp [pow_two]
      exact le_of_eq heq
    refine ⟨fun C => Fin.castLE hcardle
      ((Fintype.equivFin ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit)) (g (f C))), ?_⟩
    intro C D hCD
    apply hg.comp hf
    apply (Fintype.equivFin ((IsLocalRing.ResidueField (R v) × IsLocalRing.ResidueField (R v)) ⊕ Unit)).injective
    apply Fin.ext
    have hv := congrArg Fin.val hCD
    simpa using hv
  have hInt0 : ∀ v, 0 ≤ ∫ x in (0 : ℝ)..1, |h v x| := by
    intro v
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun x _ => abs_nonneg (h v x))
  have hh0 : ∀ v, h v 0 = 0 := by
    intro v
    obtain ⟨u, _hucont, _hubound, huh⟩ := hdens v
    rw [huh 0]
    simp
  have hlip : ∀ v, ∀ x y : ℝ, |h v x - h v y| ≤ A v / D v * |x - y| := by
    intro v x y
    obtain ⟨u, hucont, hubound, huh⟩ := hdens v
    have hdiff : h v x - h v y = ∫ z in y..x, u z := by
      rw [huh x, huh y]
      exact intervalIntegral.integral_interval_sub_left
        (hucont.intervalIntegrable 0 x) (hucont.intervalIntegrable 0 y)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y) (b := x) (C := A v / D v)
      (fun z _hz => by rw [Real.norm_eq_abs]; exact hubound z)
    rw [Real.norm_eq_abs] at hbound
    rw [hdiff]
    exact hbound
  have habs : ∀ v, ∀ x : ℝ, |h v x| ≤ A v / D v * |x| := by
    intro v x
    have h1 := hlip v x 0
    rw [hh0 v] at h1
    simpa using h1
  have hpoint : ∀ v, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |h v x| ≤ A v / D v * x := by
    intro v x hx0 _hx1
    have h1 := hlip v x 0
    rw [hh0 v] at h1
    rw [sub_zero, sub_zero, abs_of_nonneg hx0] at h1
    exact h1
  have hBint : ∀ v, (∫ x in (0 : ℝ)..1, |h v x|) ≤ A v / D v / 2 := by
    intro v
    have hcalc : (∫ x in (0 : ℝ)..1, A v / D v * x) = A v / D v / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (A v / D v * x - |h v x|) := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro x hx
      have hle := hpoint v x hx.1 hx.2
      linarith
    rw [intervalIntegral.integral_sub (f := fun x => A v / D v * x)
      (g := fun x => |h v x|)
      ((continuous_id.const_mul (A v / D v)).intervalIntegrable 0 1)
      ((hcont v).abs.intervalIntegrable 0 1), hcalc] at hnn
    linarith
  have hscaledabs : ∀ v, ∀ x : ℝ, |D v * h v x| ≤ A v * |x| := by
    intro v x
    calc |D v * h v x| = D v * |h v x| := by
          rw [abs_mul, abs_of_pos (hDpos v)]
      _ ≤ D v * (A v / D v * |x|) :=
          mul_le_mul_of_nonneg_left (habs v x) (le_of_lt (hDpos v))
      _ = (D v * (A v / D v)) * |x| := by rw [← mul_assoc]
      _ = A v * |x| := by rw [mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))]
  have hscaledlip : ∀ v, ∀ x y : ℝ, |D v * h v x - D v * h v y| ≤ A v * |x - y| := by
    intro v x y
    calc |D v * h v x - D v * h v y| = D v * |h v x - h v y| := by
          rw [← mul_sub, abs_mul, abs_of_pos (hDpos v)]
      _ ≤ D v * (A v / D v * |x - y|) :=
          mul_le_mul_of_nonneg_left (hlip v x y) (le_of_lt (hDpos v))
      _ = (D v * (A v / D v)) * |x - y| := by rw [← mul_assoc]
      _ = A v * |x - y| := by rw [mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))]
  have hscaledint : ∀ v, (∫ x in (0 : ℝ)..1, |D v * h v x|) ≤ A v / 2 := by
    intro v
    calc (∫ x in (0 : ℝ)..1, |D v * h v x|)
        = ∫ x in (0 : ℝ)..1, D v * |h v x| := by
          apply intervalIntegral.integral_congr
          intro x _
          show |D v * h v x| = D v * |h v x|
          rw [abs_mul, abs_of_pos (hDpos v)]
      _ = D v * ∫ x in (0 : ℝ)..1, |h v x| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ D v * (A v / D v / 2) :=
          mul_le_mul_of_nonneg_left (hBint v) (le_of_lt (hDpos v))
      _ = (D v * (A v / D v)) / 2 := by ring
      _ = A v / 2 := by rw [mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))]
  have hsignedabs : ∀ v, ∀ x : ℝ, 0 ≤ x → -(A v * x) ≤ D v * h v x ∧ D v * h v x ≤ A v * x := by
    intro v x hx
    have h1 := hscaledabs v x
    rw [abs_of_nonneg hx] at h1
    exact abs_le.mp h1
  have hsignedlip : ∀ v, ∀ x y : ℝ, y ≤ x → -(A v * (x - y)) ≤ D v * h v x - D v * h v y ∧ D v * h v x - D v * h v y ≤ A v * (x - y) := by
    intro v x y hxy
    have h1 := hscaledlip v x y
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
    exact abs_le.mp h1
  have hsignedint : ∀ v, |∫ x in (0 : ℝ)..1, D v * h v x| ≤ A v / 2 := by
    intro v
    calc |∫ x in (0 : ℝ)..1, D v * h v x|
        = ‖∫ x in (0 : ℝ)..1, D v * h v x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (0 : ℝ)..1, ‖D v * h v x‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ x in (0 : ℝ)..1, |D v * h v x| := by
          apply intervalIntegral.integral_congr
          intro x _
          show ‖D v * h v x‖ = |D v * h v x|
          rw [Real.norm_eq_abs]
      _ ≤ A v / 2 := hscaledint v
  have hzero : ∀ v, A v = 0 → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → h v x = 0 := by
    intro v hv x hx0 hx1
    have hle : |h v x| ≤ 0 := by
      calc |h v x| ≤ A v / D v * x := hpoint v x hx0 hx1
        _ = 0 := by rw [hv]; ring
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hωeq : ∀ v, ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| := by
    intro v
    rw [hω v,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hcont v).abs.intervalIntegrable 0 1)]
    simp
  have hω1 : ∀ v, 1 ≤ ω v := by
    intro v
    rw [hωeq v]
    have hnn := hInt0 v
    linarith
  have hωpos : ∀ v, 0 < ω v :=
    fun v => lt_of_lt_of_le one_pos (hω1 v)
  have hωle : ∀ v, ω v ≤ 1 + A v / D v / 2 := by
    intro v
    rw [hωeq v]
    have hle := hBint v
    linarith
  have hωone : ∀ v, A v / D v = 0 → ω v = 1 := by
    intro v hv
    have hle : (∫ x in (0 : ℝ)..1, |h v x|) ≤ 0 := by
      have hle2 := hBint v
      rw [hv] at hle2
      calc (∫ x in (0 : ℝ)..1, |h v x|) ≤ (0 : ℝ) / 2 := hle2
        _ = 0 := by norm_num
    rw [hωeq v, le_antisymm hle (hInt0 v)]
    simp
  have hωt : ∀ v ∈ t, ω v = 1 := fun v hv => hωone v (by simp [hLt v hv])
  have hωout : ∀ v, v ∉ s → ω v = 1 :=
    fun v hv => hωone v (by simp [hLout v hv])
  have hlogω : ∀ v, Real.log (ω v) ≤ A v / D v / 2 := by
    intro v
    have h1 := Real.log_le_sub_one_of_pos (hωpos v)
    have h2 : ω v - 1 ≤ A v / D v / 2 := by
      have := hωle v
      linarith
    exact le_trans h1 h2
  have hratio0 : ∀ v, 0 ≤ A v / D v :=
    fun v => div_nonneg (hA0 v) (le_of_lt (hDpos v))
  have hDratio : ∀ v, D v * (A v / D v) = A v :=
    fun v => mul_div_cancel₀ (A v) (ne_of_gt (hDpos v))
  have hhalf : ∀ v, A v / (2 * D v) = A v / D v / 2 := by
    intro v
    rw [div_div, mul_comm (2 : ℝ) (D v)]
  have hωle2 : ∀ v, ω v ≤ 1 + A v / (2 * D v) := by
    intro v
    rw [hhalf v]
    exact hωle v
  have hF1 : ∀ v, 1 ≤ ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) := by
    intro v
    have hc1 : (1 : ℝ) ≤ (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) := by
      exact_mod_cast hcard1 v
    have hmul := mul_le_mul hc1 (hω1 v) zero_le_one
      (Nat.cast_nonneg _)
    simpa using hmul
  have hFpos : ∀ v, 0 < ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) :=
    fun v => lt_of_lt_of_le one_pos (hF1 v)
  have hFout : ∀ v, v ∉ s → ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) = 1 := by
    intro v hv
    rw [hcout v hv, hωout v hv]
    simp
  have hFt : ∀ v ∈ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) = 1 := by
    intro v hv
    rw [hct v hv, hωt v hv]
    simp
  have hFle : ∀ v, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ≤ (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + A v / D v / 2) := by
    intro v
    have hc : (Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) ≤ (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hcardCOMP v
    exact mul_le_mul hc (hωle v) (le_of_lt (hωpos v))
      (Nat.cast_nonneg _)
  have hfinF : finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) =
      ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Finset.mem_coe]
    simp only [Function.mulSupport, Set.mem_ofPred_eq] at hv
    by_contra hnot
    apply hv
    by_cases hs : v ∈ s
    · by_cases ht : v ∈ t
      · exact hFt v ht
      · exact absurd (Finset.mem_sdiff.mpr ⟨hs, ht⟩) hnot
    · exact hFout v hs
  have hfinω : finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Finset.mem_coe]
    simp only [Function.mulSupport, Set.mem_ofPred_eq] at hv
    by_contra hnot
    apply hv
    by_cases hs : v ∈ s
    · by_cases ht : v ∈ t
      · exact hωt v ht
      · exact absurd (Finset.mem_sdiff.mpr ⟨hs, ht⟩) hnot
    · exact hωout v hs
  have hprodle : ∀ (u : Finset ι) (a b : ι → ℝ),
      (∀ v ∈ u, 0 ≤ a v) → (∀ v ∈ u, a v ≤ b v) →
      ∏ v ∈ u, a v ≤ ∏ v ∈ u, b v := by
    intro u
    induction u using Finset.induction with
    | empty =>
      intro a b _ _
      simp
    | insert x u hx ih =>
      intro a b ha hab
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have h1 := ih a b
        (fun v hv => ha v (Finset.mem_insert_of_mem hv))
        (fun v hv => hab v (Finset.mem_insert_of_mem hv))
      have hprodnn : 0 ≤ ∏ v ∈ u, a v :=
        Finset.prod_nonneg
          (fun v hv => ha v (Finset.mem_insert_of_mem hv))
      exact mul_le_mul (hab x (Finset.mem_insert_self x u)) h1
        hprodnn (le_trans (ha x (Finset.mem_insert_self x u))
          (hab x (Finset.mem_insert_self x u)))
  have hperiod0 : ∀ v, ∃ a d : ℝ, ∃ u : ℝ → ℝ, Continuous (u) ∧ (∀ x : ℝ, -a ≤ u x ∧ u x ≤ a) ∧ (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y / d) ∧ 0 ≤ a ∧ a ≤ A v ∧ d = D v ∧ (∀ a' : ℝ, (∀ x : ℝ, -a' ≤ u x ∧ u x ≤ a') → a ≤ a') ∧ (∀ x : ℝ, HasStrictDerivAt (h v) (u x / d) x) ∧ h v 0 = 0 ∧ (∀ x y : ℝ, h v y - h v x = ∫ z in x..y, u z / d) ∧ (∀ x : ℝ, d * h v x = ∫ y in (0 : ℝ)..x, u y) ∧ ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| ∧ ω v ≤ 1 + a / d / 2 ∧ (a = 0 ↔ ∀ x : ℝ, h v x = 0) ∧ (A v = 0 → a = 0) ∧ IsLUB (Set.range fun x => |u x|) (a) ∧ 0 < d ∧ 1 ≤ ω v ∧ Real.log (ω v) ≤ a / d / 2 ∧ ω v = ∫ x in (0 : ℝ)..1, (1 + |h v x|) ∧ ω v ≤ Real.exp (a / d / 2) ∧ -(a / d / 2) ≤ Real.log ((ω v)⁻¹) ∧ (a = 0 → ω v = 1) := by
    intro v
    obtain ⟨u, hucont, hubound, huh⟩ := hdens0 v
    set a : ℝ := sSup (Set.range fun x => |u x|) with hadef
    have hbdd : BddAbove (Set.range fun x => |u x|) := by
      refine ⟨A v, ?_⟩
      rintro r ⟨x, rfl⟩
      exact abs_le.mpr (hubound x)
    have hne : (Set.range fun x => |u x|).Nonempty := ⟨|u 0|, 0, rfl⟩
    have ha0 : 0 ≤ a :=
      le_trans (abs_nonneg (u 0)) (le_csSup hbdd ⟨0, rfl⟩)
    have haA : a ≤ A v := by
      apply csSup_le hne
      rintro r ⟨x, rfl⟩
      exact abs_le.mpr (hubound x)
    have hub : ∀ x : ℝ, -a ≤ u x ∧ u x ≤ a :=
      fun x => abs_le.mp (le_csSup hbdd ⟨x, rfl⟩)
    have hmin : ∀ a' : ℝ, (∀ x : ℝ, -a' ≤ u x ∧ u x ≤ a') → a ≤ a' := by
      intro a' ha'
      apply csSup_le hne
      rintro r ⟨x, rfl⟩
      exact abs_le.mpr (ha' x)
    have huniqU : ∀ u' : ℝ → ℝ, Continuous u' →
        (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u' y / D v) → u' = u := by
      intro u' hu'cont hu'h
      funext x
      have hderiv : ∀ w : ℝ → ℝ, Continuous w →
          (∀ t : ℝ, h v t = ∫ y in (0 : ℝ)..t, w y / D v) →
          HasDerivAt (h v) (w x / D v) x := by
        intro w hwcont hwh
        have heq : h v = fun t => ∫ y in (0 : ℝ)..t, w y / D v :=
          funext hwh
        rw [heq]
        exact (intervalIntegral.integral_hasStrictDerivAt_right
          ((hwcont.div_const (D v)).intervalIntegrable 0 x)
          ((hwcont.div_const (D v)).stronglyMeasurableAtFilter _ _)
          (hwcont.div_const (D v)).continuousAt).hasDerivAt
      have heq2 := (hderiv u' hu'cont hu'h).unique
        (hderiv u hucont huh)
      have hmul := congrArg (· * D v) heq2
      simp only [div_mul_cancel₀ _ (ne_of_gt (hDpos v))] at hmul
      exact hmul
    have hderivAll : ∀ x : ℝ, HasDerivAt (h v) (u x / D v) x := by
      intro x
      have heq : h v = fun t => ∫ y in (0 : ℝ)..t, u y / D v :=
        funext huh
      rw [heq]
      exact (intervalIntegral.integral_hasStrictDerivAt_right
        ((hucont.div_const (D v)).intervalIntegrable 0 x)
        ((hucont.div_const (D v)).stronglyMeasurableAtFilter _ _)
        (hucont.div_const (D v)).continuousAt).hasDerivAt
    have hderivEq : deriv (h v) = fun x => u x / D v :=
      funext fun x => (hderivAll x).deriv
    have hcontDeriv : Continuous (deriv (h v)) := by
      rw [hderivEq]
      exact hucont.div_const _
    have huEq : u = fun x => D v * deriv (h v) x := by
      funext x
      rw [hderivEq]
      simp only []
      rw [mul_comm (D v) (u x / D v),
        div_mul_cancel₀ _ (ne_of_gt (hDpos v))]
    have hstrictAll : ∀ x : ℝ, HasStrictDerivAt (h v) (u x / D v) x := by
      intro x
      have heq : h v = fun t => ∫ y in (0 : ℝ)..t, u y / D v :=
        funext huh
      rw [heq]
      exact intervalIntegral.integral_hasStrictDerivAt_right
        ((hucont.div_const (D v)).intervalIntegrable 0 x)
        ((hucont.div_const (D v)).stronglyMeasurableAtFilter _ _)
        (hucont.div_const (D v)).continuousAt
    have hpathAdd : ∀ x y : ℝ, h v y - h v x = ∫ z in x..y, u z / D v := by
      intro x y
      rw [huh y, huh x]
      exact intervalIntegral.integral_interval_sub_left
        ((hucont.div_const (D v)).intervalIntegrable 0 y)
        ((hucont.div_const (D v)).intervalIntegrable 0 x)
    have harea : ∀ x : ℝ, D v * h v x = ∫ y in (0 : ℝ)..x, u y := by
      intro x
      rw [huh x, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _hy
      show D v * (u y / D v) = u y
      rw [mul_comm (D v) (u y / D v),
        div_mul_cancel₀ (u y) (ne_of_gt (hDpos v))]
    have huniqPath : ∀ g : ℝ → ℝ, (∀ x : ℝ, HasDerivAt g (u x / D v) x) →
        ∃ c : ℝ, g = (fun x => h v x + c) ∧ c = g 0 := by
      intro g hg
      have hdiff : ∀ x : ℝ, HasDerivAt (g - h v) 0 x := by
        intro x
        have hsub := (hg x).sub (hderivAll x)
        rw [sub_self] at hsub
        exact hsub
      have hconst : ∀ x y : ℝ, x < y → g y - h v y = g x - h v x := by
        intro x y hxy
        obtain ⟨ξ, _hξ, hξeq⟩ := exists_deriv_eq_slope
          (g - h v) hxy
          (continuous_iff_continuousAt.mpr
            (fun t => (hdiff t).continuousAt)).continuousOn
          (fun z _ => (hdiff z).differentiableAt.differentiableWithinAt)
        rw [(hdiff ξ).deriv] at hξeq
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
        have hmul := congrArg (· * (y - x)) hξeq
        rw [zero_mul, div_mul_cancel₀ _ hyx] at hmul
        simp only [Pi.sub_apply] at hmul
        linarith
      refine ⟨g 0, ?_, rfl⟩
      funext x
      rcases lt_trichotomy x 0 with hx | hx | hx
      · have h1 := hconst x 0 hx
        rw [hh0 v] at h1
        linarith
      · rw [hx, hh0 v]
        simp
      · have h1 := hconst 0 x hx
        rw [hh0 v] at h1
        linarith
    have hvarEq : (∫ x in (0 : ℝ)..1, |deriv (h v) x|) =
        (∫ x in (0 : ℝ)..1, |u x|) / D v := by
      rw [hderivEq]
      simp only []
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro x _hx
      show |u x / D v| = |u x| / D v
      rw [abs_div, abs_of_pos (hDpos v)]
    have hdivMono : ∀ p q : ℝ, p ≤ q → p / D v ≤ q / D v := by
      intro p q hpq
      have hmul := mul_le_mul_of_nonneg_right hpq
        (le_of_lt (inv_pos.mpr (hDpos v)))
      simpa [div_eq_mul_inv] using hmul
    have hvarLe : (∫ x in (0 : ℝ)..1, |deriv (h v) x|) ≤ a / D v := by
      rw [hvarEq]
      apply hdivMono
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (a - |u x|) := by
        apply intervalIntegral.integral_nonneg zero_le_one
        intro x _hx
        have hle : |u x| ≤ a := abs_le.mpr (hub x)
        linarith
      rw [intervalIntegral.integral_sub (f := fun _ => a)
        (g := fun x => |u x|)
        (continuous_const.intervalIntegrable 0 1)
        (hucont.abs.intervalIntegrable 0 1)] at hnn
      have hconstInt : (∫ _x in (0 : ℝ)..1, a) = a := by
        rw [intervalIntegral.integral_const]
        simp
      rw [hconstInt] at hnn
      linarith
    have hend : (∫ x in (0 : ℝ)..1, deriv (h v) x) = h v 1 := by
      rw [hderivEq]
      simp only []
      have h1 := hpathAdd 0 1
      rw [hh0 v, sub_zero] at h1
      exact h1.symm
    have hvarEnd : |h v 1| ≤ ∫ x in (0 : ℝ)..1, |deriv (h v) x| := by
      rw [← hend]
      have hbound := intervalIntegral.norm_integral_le_integral_norm
        (f := deriv (h v)) (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) zero_le_one
      rw [Real.norm_eq_abs] at hbound
      refine le_trans hbound ?_
      apply le_of_eq
      apply intervalIntegral.integral_congr
      intro x _hx
      exact Real.norm_eq_abs (deriv (h v) x)
    have hsupDeriv : (∀ x : ℝ, |deriv (h v) x| ≤ a / D v) ∧
        ∀ b : ℝ, (∀ x : ℝ, |deriv (h v) x| ≤ b) → a / D v ≤ b := by
      constructor
      · intro x
        rw [hderivEq]
        simp only []
        rw [abs_div, abs_of_pos (hDpos v)]
        exact hdivMono _ _ (abs_le.mpr (hub x))
      · intro b hb
        have hub2 : ∀ x : ℝ, |u x| ≤ D v * b := by
          intro x
          have hux : u x = D v * deriv (h v) x := congrFun huEq x
          rw [hux, abs_mul, abs_of_pos (hDpos v)]
          exact mul_le_mul_of_nonneg_left (hb x) (le_of_lt (hDpos v))
        have haDb : a ≤ D v * b := hmin (D v * b)
          (fun x => abs_le.mp (hub2 x))
        rw [div_le_iff₀ (hDpos v)]
        exact le_trans haDb (le_of_eq (mul_comm (D v) b))
    have hlipA : ∀ x y : ℝ, |h v x - h v y| ≤ a / D v * |x - y| := by
      intro x y
      have hdiff : h v x - h v y = ∫ z in y..x, u z / D v := by
        rw [huh x, huh y]
        exact intervalIntegral.integral_interval_sub_left
          ((hucont.div_const (D v)).intervalIntegrable 0 x)
          ((hucont.div_const (D v)).intervalIntegrable 0 y)
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun z => u z / D v) (a := y) (b := x) (C := a / D v)
        (fun z _hz => by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hDpos v)]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr (hub z))
            (le_of_lt (inv_pos.mpr (hDpos v))))
      rw [Real.norm_eq_abs] at hbound
      rw [hdiff]
      exact hbound
    have hωA : ω v ≤ 1 + a / D v / 2 := by
      have hpointL : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |h v x| ≤ a / D v * x := by
        intro x hx0 _hx1
        have h1 := hlipA x 0
        rw [hh0 v] at h1
        rw [sub_zero, sub_zero, abs_of_nonneg hx0] at h1
        exact h1
      have hcalc : (∫ x in (0 : ℝ)..1, a / D v * x) = a / D v / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (a / D v * x - |h v x|) := by
        apply intervalIntegral.integral_nonneg zero_le_one
        intro x hx
        have hle := hpointL x hx.1 hx.2
        linarith
      rw [intervalIntegral.integral_sub (f := fun x => a / D v * x)
        (g := fun x => |h v x|)
        ((continuous_id.const_mul (a / D v)).intervalIntegrable 0 1)
        ((hcont v).abs.intervalIntegrable 0 1), hcalc] at hnn
      have heq := hωeq v
      linarith
    have ha0iff : a = 0 ↔ ∀ x : ℝ, h v x = 0 := by
      constructor
      · intro ha0eq x
        have hu0 : ∀ y : ℝ, u y = 0 := by
          intro y
          have hy := hub y
          rw [ha0eq] at hy
          simp only [neg_zero] at hy
          linarith [hy.1, hy.2]
        rw [huh x]
        simp [hu0]
      · intro hh
        have hu0 := huniqU (fun _ => 0) continuous_const
          (fun x => by rw [hh x]; simp)
        have hle : a ≤ 0 := by
          apply hmin
          intro x
          have hx : u x = 0 := (congrFun hu0 x).symm
          simp [hx]
        exact le_antisymm hle ha0
    have hA0a : A v = 0 → a = 0 := by
      intro hAv
      rw [hAv] at haA
      exact le_antisymm haA ha0
    have hLUBa : IsLUB (Set.range fun x => |u x|) a := by
      constructor
      · rintro r ⟨x, rfl⟩
        exact abs_le.mpr (hub x)
      · intro b hb
        exact hmin b (fun x => abs_le.mp (hb ⟨x, rfl⟩))
    have hLUBderiv : IsLUB (Set.range fun x => |deriv (h v) x|)
        (a / D v) := by
      constructor
      · rintro r ⟨x, rfl⟩
        exact hsupDeriv.1 x
      · intro b hb
        exact hsupDeriv.2 b (fun x => hb ⟨x, rfl⟩)
    have happroxA : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, a - ε < |u x| := by
      intro ε hε
      by_contra hcon
      push_neg at hcon
      have hle : a ≤ a - ε :=
        hmin (a - ε) (fun x => abs_le.mp (hcon x))
      linarith
    have happroxD : ∀ ε : ℝ, 0 < ε →
        ∃ x : ℝ, a / D v - ε < |deriv (h v) x| := by
      intro ε hε
      by_contra hcon
      push_neg at hcon
      have hle : a / D v ≤ a / D v - ε :=
        hsupDeriv.2 (a / D v - ε) hcon
      linarith
    have huniqA : ∀ a' : ℝ, (∀ x : ℝ, -a' ≤ u x ∧ u x ≤ a') →
        (∀ a'' : ℝ, (∀ x : ℝ, -a'' ≤ u x ∧ u x ≤ a'') → a' ≤ a'') →
        a' = a := by
      intro a' ha' hmin'
      exact le_antisymm (hmin' a hub) (hmin a' ha')
    have huniqD : ∀ d' : ℝ, 0 < d' →
        (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y / d') →
        d' = D v ∨ ∀ x : ℝ, u x = 0 := by
      intro d' hd' hd'h
      by_cases hz : ∀ x : ℝ, u x = 0
      · exact Or.inr hz
      · left
        push_neg at hz
        obtain ⟨x, hx⟩ := hz
        have hderiv' : HasDerivAt (h v) (u x / d') x := by
          have heq : h v = fun t => ∫ y in (0 : ℝ)..t, u y / d' :=
            funext hd'h
          rw [heq]
          exact (intervalIntegral.integral_hasStrictDerivAt_right
            ((hucont.div_const d').intervalIntegrable 0 x)
            ((hucont.div_const d').stronglyMeasurableAtFilter _ _)
            (hucont.div_const d').continuousAt).hasDerivAt
        have heq2 : u x / d' = u x / D v :=
          hderiv'.unique (hderivAll x)
        have hcross : u x * D v = u x * d' := by
          field_simp [ne_of_gt hd', ne_of_gt (hDpos v)] at heq2
          rw [heq2]
        have h2 : D v = d' := mul_left_cancel₀ hx hcross
        exact h2.symm
    have hωge1 : 1 ≤ ω v := by
      rw [hωeq v]
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, |h v x| :=
        intervalIntegral.integral_nonneg zero_le_one
          (fun x _hx => abs_nonneg (h v x))
      linarith
    have hlogω : Real.log (ω v) ≤ a / D v / 2 := by
      have h1 : Real.log (ω v) ≤ ω v - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hωge1)
      have h2 : ω v - 1 ≤ a / D v / 2 := by linarith [hωA]
      exact le_trans h1 h2
    have hωsub : ω v - 1 = ∫ x in (0 : ℝ)..1, |h v x| := by
      rw [hωeq v]
      simp
    have hperEnv : ∀ x : ℝ, 1 + |h v x| ≤ 1 + a / D v * |x| := by
      intro x
      have h1 := hlipA x 0
      rw [hh0 v, sub_zero, sub_zero] at h1
      linarith
    have hperAreaLe : (∫ x in (0 : ℝ)..1, |h v x|) ≤ a / D v / 2 := by
      have heq := hωeq v
      linarith
    have hperSubLe : ω v - 1 ≤ a / D v / 2 := by linarith
    have hperPos : 0 < ω v := lt_of_lt_of_le zero_lt_one hωge1
    have hperExpLog : Real.exp (Real.log (ω v)) = ω v :=
      Real.exp_log hperPos
    have hperExpLe : ω v ≤ Real.exp (a / D v / 2) := by
      rw [← hperExpLog]
      exact Real.exp_le_exp.mpr hlogω
    have hperInvLe : (ω v)⁻¹ ≤ 1 := by
      have h1 : (ω v)⁻¹ ≤ (1 : ℝ)⁻¹ := inv_anti₀ zero_lt_one hωge1
      simpa using h1
    have hperLogInv : -(a / D v / 2) ≤ Real.log ((ω v)⁻¹) := by
      rw [Real.log_inv]
      linarith
    have hperA0 : a = 0 → ω v = 1 := by
      intro ha
      have hh := ha0iff.mp ha
      rw [hωeq v]
      simp [hh]
    exact ⟨a, D v, u, hucont, hub, huh, ha0, haA, rfl, hmin, hstrictAll,
      hh0 v, hpathAdd, harea, hωeq v, hωA, ha0iff, hA0a,
      hLUBa, hDpos v, hωge1, hlogω,
      hω v, hperExpLe, hperLogInv, hperA0⟩
  choose acan dcan ucan hperiodv using hperiod0
  have hratio : ∀ v, acan v / dcan v ≤ A v / D v := by
    intro v
    rw [(hperiodv v).2.2.2.2.2.1, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hperiodv v).2.2.2.2.1 (le_of_lt (inv_pos.mpr (hDpos v)))
  have hfinpos : (0 : ℝ) < finprod (fun v => ω v) := by
    rw [hfinω]
    exact Finset.prod_pos (fun v _ => hωpos v)
  have hlogfinAD : Real.log (finprod (fun v => ω v)) ≤
      ∑ v ∈ s \ t, A v / D v / 2 := by
    rw [hfinω, Real.log_prod (fun v _ => ne_of_gt (hωpos v))]
    exact Finset.sum_le_sum (fun v _ => hlogω v)
  have hperv : ∀ v, Continuous (ucan v) ∧ (∀ x : ℝ, -acan v ≤ ucan v x ∧ ucan v x ≤ acan v) ∧ (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, ucan v y / dcan v) ∧ 0 ≤ acan v ∧ acan v ≤ A v ∧ dcan v = D v ∧ (∀ x : ℝ, HasStrictDerivAt (h v) (ucan v x / dcan v) x) ∧ ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| ∧ ω v ≤ 1 + acan v / dcan v / 2 ∧ (acan v = 0 ↔ ∀ x : ℝ, h v x = 0) ∧ (A v = 0 → acan v = 0) ∧ 0 < dcan v ∧ 1 ≤ ω v ∧ Real.log (ω v) ≤ acan v / dcan v / 2 ∧ (acan v = 0 → ω v = 1) ∧ acan v / dcan v ≤ A v / D v ∧ ω v ≤ 1 + A v / D v / 2 ∧ Real.log (ω v) ≤ A v / D v / 2 := by
    intro v
    exact ⟨(hperiodv v).1, (hperiodv v).2.1, (hperiodv v).2.2.1, (hperiodv v).2.2.2.1, (hperiodv v).2.2.2.2.1, (hperiodv v).2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (by rw [(hperiodv v).2.2.2.2.2.1, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hperiodv v).2.2.2.2.1 (le_of_lt (inv_pos.mpr (hDpos v)))), hωle v, hlogω v⟩
  have hcardpos : (0 : ℝ) < finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) := by
    rw [hfinF]
    exact Finset.prod_pos (fun v _ => hFpos v)
  have hlogcard : Real.log (finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v))) ≤ ∑ v ∈ s \ t, Real.log ((((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + A v / D v / 2)) := by
    rw [hfinF, Real.log_prod (fun v _ => ne_of_gt (hFpos v))]
    apply Finset.sum_le_sum
    intro v _
    exact Real.log_le_log (hFpos v) (hFle v)
  have hperiod : (∃ a d : ι → ℝ, ∃ u : ι → ℝ → ℝ, (∀ v, Continuous (u v) ∧ (∀ x : ℝ, -a v ≤ u v x ∧ u v x ≤ a v) ∧ (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u v y / d v) ∧ 0 ≤ a v ∧ a v ≤ A v ∧ d v = D v ∧ (∀ x : ℝ, HasStrictDerivAt (h v) (u v x / d v) x) ∧ ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| ∧ ω v ≤ 1 + a v / d v / 2 ∧ (a v = 0 ↔ ∀ x : ℝ, h v x = 0) ∧ (A v = 0 → a v = 0) ∧ 0 < d v ∧ 1 ≤ ω v ∧ Real.log (ω v) ≤ a v / d v / 2 ∧ (a v = 0 → ω v = 1) ∧ a v / d v ≤ A v / D v ∧ ω v ≤ 1 + A v / D v / 2 ∧ Real.log (ω v) ≤ A v / D v / 2) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ Real.log (finprod (fun v => ω v)) = ∑ v ∈ s \ t, Real.log (ω v) ∧ (∑ v ∈ s \ t, Real.log (ω v)) ≤ ∑ v ∈ s \ t, A v / D v / 2 ∧ Real.log (finprod (fun v => ω v)) ≤ ∑ v ∈ s \ t, A v / D v / 2 ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ≤ (∏ v ∈ s \ t, (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ)) * Real.exp (∑ v ∈ s \ t, A v / D v / 2) ∧ (∑ v ∈ s \ t, (ω v - 1) * D v) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, Real.log (ω v) * D v) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |D v * h v x|) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, Real.log (ω v) / 8796093022208) ≤ ∑ v ∈ s \ t, A v / D v / 17592186044416 ∧ (∑ v ∈ s \ t, 8796093022208 * (ω v - 1)) ≤ ∑ v ∈ s \ t, 4398046511104 * (A v / D v) ∧ (finprod (fun v => ω v)) ^ 8796093022208 ≤ Real.exp (∑ v ∈ s \ t, 4398046511104 * (A v / D v))) := by
    refine ⟨acan, dcan, ucan, hperv, hfinω, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfinω]
      have hle := hprodle (s \ t) (fun _ => (1 : ℝ)) ω
        (fun v _ => zero_le_one)
        (fun v _ => (hperiodv v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      simpa using hle
    · rw [hfinω]
      exact Real.log_prod (fun v _ => ne_of_gt (hωpos v))
    · exact Finset.sum_le_sum (fun v _ => hlogω v)
    · exact hlogfinAD
    · have honepos : ∀ v ∈ s \ t, (0 : ℝ) < 1 + A v / D v / 2 := by
        intro v _
        have hr : 0 ≤ A v / D v / 2 :=
          div_nonneg (hratio0 v) (by norm_num)
        linarith
      have hlogone : ∀ v ∈ s \ t,
          Real.log (1 + A v / D v / 2) ≤ A v / D v / 2 := by
        intro v hv
        have h1 := Real.log_le_sub_one_of_pos (honepos v hv)
        linarith
      have hprodone : (∏ v ∈ s \ t, (1 + A v / D v / 2)) ≤
          Real.exp (∑ v ∈ s \ t, A v / D v / 2) := by
        have hpos : 0 < ∏ v ∈ s \ t, (1 + A v / D v / 2) :=
          Finset.prod_pos honepos
        calc (∏ v ∈ s \ t, (1 + A v / D v / 2)) =
              Real.exp (Real.log (∏ v ∈ s \ t, (1 + A v / D v / 2))) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp (∑ v ∈ s \ t, A v / D v / 2) :=
              Real.exp_le_exp.mpr (by
                rw [Real.log_prod (fun v hv => ne_of_gt (honepos v hv))]
                exact Finset.sum_le_sum hlogone)
      calc finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) =
            ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) := hfinF
        _ ≤ ∏ v ∈ s \ t, ((((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ) * (1 + A v / D v / 2)) :=
            hprodle _ _ _ (fun v _ => le_of_lt (hFpos v))
              (fun v _ => hFle v)
        _ = (∏ v ∈ s \ t, (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ)) *
              (∏ v ∈ s \ t, (1 + A v / D v / 2)) :=
            Finset.prod_mul_distrib
        _ ≤ (∏ v ∈ s \ t, (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ)) *
              Real.exp (∑ v ∈ s \ t, A v / D v / 2) :=
            mul_le_mul_of_nonneg_left hprodone
              (Finset.prod_nonneg (fun v _ => Nat.cast_nonneg _))
    · apply Finset.sum_le_sum
      intro v _
      have hD : (0 : ℝ) < D v := hDpos v
      have h2 : ω v - 1 ≤ A v / D v / 2 := by
        have h1 := hωle v
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hD)
      have heq : A v / D v / 2 * D v = A v / 2 := by
        field_simp [ne_of_gt hD]
      rw [heq] at h3
      exact h3
    · apply Finset.sum_le_sum
      intro v _
      have hD : (0 : ℝ) < D v := hDpos v
      have h3 := mul_le_mul_of_nonneg_right (hlogω v) (le_of_lt hD)
      have heq : A v / D v / 2 * D v = A v / 2 := by
        field_simp [ne_of_gt hD]
      rw [heq] at h3
      exact h3
    · exact Finset.sum_le_sum (fun v _ => hscaledint v)
    · apply Finset.sum_le_sum
      intro v _
      have h1 := hlogω v
      linarith
    · apply Finset.sum_le_sum
      intro v _
      have h1 := hωle v
      linarith
    · have hlogpow : Real.log ((finprod (fun v => ω v)) ^ 32) ≤
          ∑ v ∈ s \ t, 16 * (A v / D v) := by
        have hlogeq : Real.log ((finprod (fun v => ω v)) ^ 32) =
            32 * Real.log (finprod (fun v => ω v)) := by
          rw [Real.log_pow]
          push_cast
          ring
        have heq : 32 * (∑ v ∈ s \ t, A v / D v / 2) =
            ∑ v ∈ s \ t, 16 * (A v / D v) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          ring
        rw [hlogeq]
        have h2 : 32 * Real.log (finprod (fun v => ω v)) ≤
            32 * (∑ v ∈ s \ t, A v / D v / 2) := by
          linarith [hlogfinAD]
        rwa [heq] at h2
      have h32 : (finprod (fun v => ω v)) ^ 32 ≤
          Real.exp (∑ v ∈ s \ t, 16 * (A v / D v)) := by
        have hexp : Real.exp (Real.log ((finprod (fun v => ω v)) ^ 32)) ≤
            Real.exp (∑ v ∈ s \ t, 16 * (A v / D v)) :=
          Real.exp_le_exp.mpr hlogpow
        rwa [Real.exp_log (pow_pos hfinpos 32)] at hexp
      have hsq : ((finprod (fun v => ω v)) ^ 32) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul h32 h32 (le_of_lt (pow_pos hfinpos 32))
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have hsq2 : (((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2 ≤
          ((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq hsq (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq3 : ((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2 ≤
          (((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq2 hsq2 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq4 : (((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq3 hsq3 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq5 : ((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq4 hsq4 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq6 : (((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq5 hsq5 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq7 : ((((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq6 hsq6 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq8 : (((((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq7 hsq7 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq9 : ((((((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq8 hsq8 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq10 : (((((((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq9 hsq9 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have hsq11 : ((((((((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul hsq10 hsq10 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have heq1a : ((((((((((((finprod (fun v => ω v)) ^ 32) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
          (finprod (fun v => ω v)) ^ (65536 : ℕ) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have heq2a : (((((((((((Real.exp (∑ v ∈ s \ t, 16 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmida : (finprod (fun v => ω v)) ^ 65536 ≤
          Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v)) := by
        rw [← heq1a, ← heq2a]
        exact hsq11
      have hnnall : ∀ n : ℕ, 0 ≤ (finprod (fun v => ω v)) ^ n :=
        fun n => pow_nonneg (le_of_lt hfinpos) n
      have htsq : ((finprod (fun v => ω v)) ^ 65536) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmida hmida (hnnall 65536)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have htsq2 : (((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2 ≤
          ((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq htsq (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq3 : ((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2 ≤
          (((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq2 htsq2 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq4 : (((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq3 htsq3 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq5 : ((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq4 htsq4 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq6 : (((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq5 htsq5 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq7 : ((((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq6 htsq6 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq8 : (((((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq7 htsq7 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq9 : ((((((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq8 htsq8 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq10 : (((((((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          ((((((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq9 htsq9 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have htsq11 : ((((((((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
          (((((((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
        have hmul := mul_le_mul htsq10 htsq10 (sq_nonneg _) (sq_nonneg _)
        simpa [pow_two] using hmul
      have heq1b : ((((((((((((finprod (fun v => ω v)) ^ 65536) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
          (finprod (fun v => ω v)) ^ (134217728 : ℕ) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have heq2b : (((((((((((Real.exp (∑ v ∈ s \ t, 32768 * (A v / D v))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 67108864 * (A v / D v)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidb : (finprod (fun v => ω v)) ^ 134217728 ≤
          Real.exp (∑ v ∈ s \ t, 67108864 * (A v / D v)) := by
        rw [← heq1b, ← heq2b]
        exact htsq11
      have husq : ((finprod (fun v => ω v)) ^ 134217728) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 67108864 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidb hmidb (hnnall 134217728)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1c : ((finprod (fun v => ω v)) ^ 134217728) ^ 2 =
          (finprod (fun v => ω v)) ^ (268435456 : ℕ) := by
        rw [← pow_mul]
      have heq2c : (Real.exp (∑ v ∈ s \ t, 67108864 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 134217728 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidc : (finprod (fun v => ω v)) ^ 268435456 ≤
          Real.exp (∑ v ∈ s \ t, 134217728 * (A v / D v)) := by
        rw [← heq1c, ← heq2c]
        exact husq
      have hvsq : ((finprod (fun v => ω v)) ^ 268435456) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 134217728 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidc hmidc (hnnall 268435456)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1d : ((finprod (fun v => ω v)) ^ 268435456) ^ 2 =
          (finprod (fun v => ω v)) ^ (536870912 : ℕ) := by
        rw [← pow_mul]
      have heq2d : (Real.exp (∑ v ∈ s \ t, 134217728 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 268435456 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidd : (finprod (fun v => ω v)) ^ 536870912 ≤
          Real.exp (∑ v ∈ s \ t, 268435456 * (A v / D v)) := by
        rw [← heq1d, ← heq2d]
        exact hvsq
      have hwsq : ((finprod (fun v => ω v)) ^ 536870912) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 268435456 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidd hmidd (hnnall 536870912)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1e : ((finprod (fun v => ω v)) ^ 536870912) ^ 2 =
          (finprod (fun v => ω v)) ^ (1073741824 : ℕ) := by
        rw [← pow_mul]
      have heq2e : (Real.exp (∑ v ∈ s \ t, 268435456 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 536870912 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmide : (finprod (fun v => ω v)) ^ 1073741824 ≤
          Real.exp (∑ v ∈ s \ t, 536870912 * (A v / D v)) := by
        rw [← heq1e, ← heq2e]
        exact hwsq
      have hxsq : ((finprod (fun v => ω v)) ^ 1073741824) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 536870912 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmide hmide (hnnall 1073741824)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1f : ((finprod (fun v => ω v)) ^ 1073741824) ^ 2 =
          (finprod (fun v => ω v)) ^ (2147483648 : ℕ) := by
        rw [← pow_mul]
      have heq2f : (Real.exp (∑ v ∈ s \ t, 536870912 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 1073741824 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidf : (finprod (fun v => ω v)) ^ 2147483648 ≤
          Real.exp (∑ v ∈ s \ t, 1073741824 * (A v / D v)) := by
        rw [← heq1f, ← heq2f]
        exact hxsq
      have hysq : ((finprod (fun v => ω v)) ^ 2147483648) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 1073741824 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidf hmidf (hnnall 2147483648)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1g : ((finprod (fun v => ω v)) ^ 2147483648) ^ 2 =
          (finprod (fun v => ω v)) ^ (4294967296 : ℕ) := by
        rw [← pow_mul]
      have heq2g : (Real.exp (∑ v ∈ s \ t, 1073741824 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 2147483648 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidg : (finprod (fun v => ω v)) ^ 4294967296 ≤
          Real.exp (∑ v ∈ s \ t, 2147483648 * (A v / D v)) := by
        rw [← heq1g, ← heq2g]
        exact hysq
      have hzsq : ((finprod (fun v => ω v)) ^ 4294967296) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 2147483648 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidg hmidg (hnnall 4294967296)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1h : ((finprod (fun v => ω v)) ^ 4294967296) ^ 2 =
          (finprod (fun v => ω v)) ^ (8589934592 : ℕ) := by
        rw [← pow_mul]
      have heq2h : (Real.exp (∑ v ∈ s \ t, 2147483648 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 4294967296 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidh : (finprod (fun v => ω v)) ^ 8589934592 ≤
          Real.exp (∑ v ∈ s \ t, 4294967296 * (A v / D v)) := by
        rw [← heq1h, ← heq2h]
        exact hzsq
      have haasq : ((finprod (fun v => ω v)) ^ 8589934592) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 4294967296 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidh hmidh (hnnall 8589934592)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1i : ((finprod (fun v => ω v)) ^ 8589934592) ^ 2 =
          (finprod (fun v => ω v)) ^ (17179869184 : ℕ) := by
        rw [← pow_mul]
      have heq2i : (Real.exp (∑ v ∈ s \ t, 4294967296 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 8589934592 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidi : (finprod (fun v => ω v)) ^ 17179869184 ≤
          Real.exp (∑ v ∈ s \ t, 8589934592 * (A v / D v)) := by
        rw [← heq1i, ← heq2i]
        exact haasq
      have habsq : ((finprod (fun v => ω v)) ^ 17179869184) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 8589934592 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidi hmidi (hnnall 17179869184)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1j : ((finprod (fun v => ω v)) ^ 17179869184) ^ 2 =
          (finprod (fun v => ω v)) ^ (34359738368 : ℕ) := by
        rw [← pow_mul]
      have heq2j : (Real.exp (∑ v ∈ s \ t, 8589934592 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 17179869184 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidj : (finprod (fun v => ω v)) ^ 34359738368 ≤
          Real.exp (∑ v ∈ s \ t, 17179869184 * (A v / D v)) := by
        rw [← heq1j, ← heq2j]
        exact habsq
      have hacsq : ((finprod (fun v => ω v)) ^ 34359738368) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 17179869184 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidj hmidj (hnnall 34359738368)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1k : ((finprod (fun v => ω v)) ^ 34359738368) ^ 2 =
          (finprod (fun v => ω v)) ^ (68719476736 : ℕ) := by
        rw [← pow_mul]
      have heq2k : (Real.exp (∑ v ∈ s \ t, 17179869184 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 34359738368 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidk : (finprod (fun v => ω v)) ^ 68719476736 ≤
          Real.exp (∑ v ∈ s \ t, 34359738368 * (A v / D v)) := by
        rw [← heq1k, ← heq2k]
        exact hacsq
      have hadsq : ((finprod (fun v => ω v)) ^ 68719476736) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 34359738368 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidk hmidk (hnnall 68719476736)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1l : ((finprod (fun v => ω v)) ^ 68719476736) ^ 2 =
          (finprod (fun v => ω v)) ^ (137438953472 : ℕ) := by
        rw [← pow_mul]
      have heq2l : (Real.exp (∑ v ∈ s \ t, 34359738368 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 68719476736 * (A v / D v)) := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring
      have hmidl : (finprod (fun v => ω v)) ^ 137438953472 ≤
          Real.exp (∑ v ∈ s \ t, 68719476736 * (A v / D v)) := by
        rw [← heq1l, ← heq2l]
        exact hadsq
      have haesq : ((finprod (fun v => ω v)) ^ 137438953472) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 68719476736 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidl hmidl (hnnall 137438953472)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1m : ((finprod (fun v => ω v)) ^ 137438953472) ^ 2 =
          (finprod (fun v => ω v)) ^ (274877906944 : ℕ) := by
        rw [← pow_mul]
      have heq2m : (Real.exp (∑ v ∈ s \ t, 68719476736 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 137438953472 * (A v / D v)) := by
        have hstep : (Real.exp (∑ v ∈ s \ t, 68719476736 * (A v / D v))) ^ 2 =
            Real.exp (∑ v ∈ s \ t, 2 * (68719476736 * (A v / D v))) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum]
          apply congrArg Real.exp
          apply Finset.sum_congr rfl
          intro v _
          push_cast
          ring
        rw [hstep]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        ring
      have hmidm : (finprod (fun v => ω v)) ^ 274877906944 ≤
          Real.exp (∑ v ∈ s \ t, 137438953472 * (A v / D v)) := by
        rw [← heq1m, ← heq2m]
        exact haesq
      have haesqn : ((finprod (fun v => ω v)) ^ 274877906944) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 137438953472 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidm hmidm (hnnall 274877906944)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1n : ((finprod (fun v => ω v)) ^ 274877906944) ^ 2 =
          (finprod (fun v => ω v)) ^ (549755813888 : ℕ) := by
        rw [← pow_mul]
      have heq2n : (Real.exp (∑ v ∈ s \ t, 137438953472 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 274877906944 * (A v / D v)) := by
        have hstepn : (Real.exp (∑ v ∈ s \ t, 137438953472 * (A v / D v))) ^ 2 =
            Real.exp (∑ v ∈ s \ t, 2 * (137438953472 * (A v / D v))) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum]
          apply congrArg Real.exp
          apply Finset.sum_congr rfl
          intro v _
          push_cast
          ring
        rw [hstepn]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        ring
      have hmidn : (finprod (fun v => ω v)) ^ 549755813888 ≤
          Real.exp (∑ v ∈ s \ t, 274877906944 * (A v / D v)) := by
        rw [← heq1n, ← heq2n]
        exact haesqn
      have haesqo : ((finprod (fun v => ω v)) ^ 549755813888) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 274877906944 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidn hmidn (hnnall 549755813888)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1o : ((finprod (fun v => ω v)) ^ 549755813888) ^ 2 =
          (finprod (fun v => ω v)) ^ (1099511627776 : ℕ) := by
        rw [← pow_mul]
      have heq2o : (Real.exp (∑ v ∈ s \ t, 274877906944 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 549755813888 * (A v / D v)) := by
        have hstepo : (Real.exp (∑ v ∈ s \ t, 274877906944 * (A v / D v))) ^ 2 =
            Real.exp (∑ v ∈ s \ t, 2 * (274877906944 * (A v / D v))) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum]
          apply congrArg Real.exp
          apply Finset.sum_congr rfl
          intro v _
          push_cast
          ring
        rw [hstepo]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        ring
      have hmido : (finprod (fun v => ω v)) ^ 1099511627776 ≤
          Real.exp (∑ v ∈ s \ t, 549755813888 * (A v / D v)) := by
        rw [← heq1o, ← heq2o]
        exact haesqo
      have haesqp : ((finprod (fun v => ω v)) ^ 1099511627776) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 549755813888 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmido hmido (hnnall 1099511627776)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1p : ((finprod (fun v => ω v)) ^ 1099511627776) ^ 2 =
          (finprod (fun v => ω v)) ^ (2199023255552 : ℕ) := by
        rw [← pow_mul]
      have heq2p : (Real.exp (∑ v ∈ s \ t, 549755813888 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 1099511627776 * (A v / D v)) := by
        have hstepp : (Real.exp (∑ v ∈ s \ t, 549755813888 * (A v / D v))) ^ 2 =
            Real.exp (∑ v ∈ s \ t, 2 * (549755813888 * (A v / D v))) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum]
          apply congrArg Real.exp
          apply Finset.sum_congr rfl
          intro v _
          push_cast
          ring
        rw [hstepp]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        ring
      have hmidp : (finprod (fun v => ω v)) ^ 2199023255552 ≤
          Real.exp (∑ v ∈ s \ t, 1099511627776 * (A v / D v)) := by
        rw [← heq1p, ← heq2p]
        exact haesqp
      have haesqq : ((finprod (fun v => ω v)) ^ 2199023255552) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 1099511627776 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidp hmidp (hnnall 2199023255552)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1q : ((finprod (fun v => ω v)) ^ 2199023255552) ^ 2 =
          (finprod (fun v => ω v)) ^ (4398046511104 : ℕ) := by
        rw [← pow_mul]
      have heq2q : (Real.exp (∑ v ∈ s \ t, 1099511627776 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 2199023255552 * (A v / D v)) := by
        have hstepq : (Real.exp (∑ v ∈ s \ t, 1099511627776 * (A v / D v))) ^ 2 =
            Real.exp (∑ v ∈ s \ t, 2 * (1099511627776 * (A v / D v))) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum]
          apply congrArg Real.exp
          apply Finset.sum_congr rfl
          intro v _
          push_cast
          ring
        rw [hstepq]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        ring
      have hmidq : (finprod (fun v => ω v)) ^ 4398046511104 ≤
          Real.exp (∑ v ∈ s \ t, 2199023255552 * (A v / D v)) := by
        rw [← heq1q, ← heq2q]
        exact haesqq
      have haesqr : ((finprod (fun v => ω v)) ^ 4398046511104) ^ 2 ≤
          (Real.exp (∑ v ∈ s \ t, 2199023255552 * (A v / D v))) ^ 2 := by
        have hmul := mul_le_mul hmidq hmidq (hnnall 4398046511104)
          (le_of_lt (Real.exp_pos _))
        simpa [pow_two] using hmul
      have heq1r : ((finprod (fun v => ω v)) ^ 4398046511104) ^ 2 =
          (finprod (fun v => ω v)) ^ (8796093022208 : ℕ) := by
        rw [← pow_mul]
      have heq2r : (Real.exp (∑ v ∈ s \ t, 2199023255552 * (A v / D v))) ^ 2 =
          Real.exp (∑ v ∈ s \ t, 4398046511104 * (A v / D v)) := by
        have hstepr : (Real.exp (∑ v ∈ s \ t, 2199023255552 * (A v / D v))) ^ 2 =
            Real.exp (∑ v ∈ s \ t, 2 * (2199023255552 * (A v / D v))) := by
          rw [← Real.exp_nat_mul, Finset.mul_sum]
          apply congrArg Real.exp
          apply Finset.sum_congr rfl
          intro v _
          push_cast
          ring
        rw [hstepr]
        apply congrArg Real.exp
        apply Finset.sum_congr rfl
        intro v _
        ring
      rwa [heq1r, heq2r] at haesqr
  refine ⟨hid, hredcoord, hprim, huniq, hresclass, htraj, hfinF,
    ?_, hperiod⟩
  · rw [hfinF]
    have hle := hprodle (s \ t) (fun _ => (1 : ℝ)) _
      (fun v _ => zero_le_one) (fun v _ => hF1 v)
    simpa using hle
