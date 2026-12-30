import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyPeriodStabilizerVolume : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (Γ K : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
      (C D : Set G),
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      IsCompact C → (∀ g : G, ∃ γ : Γ, ∃ c ∈ C, g = γ.val * c) →
      MeasureTheory.IsFundamentalDomain Γ D μ →
      let m := fun g : G => Nat.card {γ : Γ // g⁻¹ * γ.val * g ∈ K}
      ∃ S : Finset G, (↑S : Set G) ⊆ C ∧
        (∀ g : G, ∃! s : ↥S, g ∈ DoubleCoset.doubleCoset s.val Γ K) ∧
        (∀ g : G, 0 < m g) ∧
        ∀ f : G → ℂ, (∀ γ : Γ, ∀ k : K, ∀ g : G, f (γ.val * g * k.val) = f g) →
          MeasureTheory.IntegrableOn f D μ ∧
          (∫ g in D, f g ∂μ) =
            ∑ s ∈ S, (((μ (K : Set G)).toReal : ℂ) / (m s : ℂ)) * f s) := by
  classical
  intro G _ _ _ _ _ _ _ _ μ _ Γ K _ _ C D hKo hKc hCc hcov hD m
  let E : G → Set G := fun s => DoubleCoset.doubleCoset s (Γ : Set G) (K : Set G)
  have hEmem : ∀ s g, g ∈ E s ↔ ∃ γ ∈ Γ, ∃ k ∈ K, g = γ * s * k := fun s g => DoubleCoset.mem_doubleCoset
  have hEself : ∀ s, s ∈ E s := fun s => (hEmem s s).mpr ⟨1, Γ.one_mem, 1, K.one_mem, by rw [one_mul, mul_one]⟩
  have hEeq : ∀ s g, g ∈ E s → E g = E s := fun s g h => DoubleCoset.doubleCoset_eq_of_mem h
  have hTo : ∀ (s : G) (γ : Γ), IsOpen {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} := fun s γ =>
    hKo.preimage (continuous_const.mul (continuous_const.mul continuous_id))
  have hEu : ∀ s, E s = ⋃ γ : Γ, {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} := by
    intro s
    ext g
    rw [hEmem, Set.mem_iUnion]
    constructor
    · rintro ⟨γ, hγ, k, hk, rfl⟩
      refine ⟨⟨γ, hγ⟩, ?_⟩
      change s⁻¹ * (γ⁻¹ * (γ * s * k)) ∈ K
      rw [show s⁻¹ * (γ⁻¹ * (γ * s * k)) = k by group]
      exact hk
    · rintro ⟨γ, hγ⟩
      exact ⟨γ.1, γ.2, _, hγ, by group⟩
  have hEo : ∀ s, IsOpen (E s) := fun s => by rw [hEu]; exact isOpen_iUnion (hTo s)
  have hfin : ∀ g : G, Finite {γ : Γ // g⁻¹ * γ.val * g ∈ K} := by
    intro g
    have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
    have h1 : IsCompact ((fun x : G => g * x * g⁻¹) '' (K : Set G)) :=
      hKc.image ((continuous_const.mul continuous_id).mul continuous_const)
    have h2 : IsCompact ((Subtype.val : Γ → G) ⁻¹' ((fun x : G => g * x * g⁻¹) '' (K : Set G))) :=
      hcl.isClosedEmbedding_subtypeVal.isCompact_preimage h1
    have h3 := h2.finite_of_discrete
    refine Set.Finite.to_subtype (s := {γ : Γ | g⁻¹ * γ.val * g ∈ K}) (h3.subset fun γ hγ => ?_)
    exact ⟨g⁻¹ * γ.val * g, hγ, by group⟩
  have hmpos : ∀ g, 0 < m g := fun g => by
    haveI := hfin g
    haveI : Nonempty {γ : Γ // g⁻¹ * γ.val * g ∈ K} := ⟨⟨1, by
      rw [show g⁻¹ * (1 : Γ).val * g = 1 by rw [Subgroup.coe_one, mul_one, inv_mul_cancel]]; exact K.one_mem⟩⟩
    exact Nat.card_pos
  have hcount : ∀ s g : G, (∑' γ : Γ, Set.indicator {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} (fun _ => (1 : ENNReal)) g) =
      Set.indicator (E s) (fun _ => (m s : ENNReal)) g := by
    intro s g
    let Q : Set Γ := {γ | s⁻¹ * (γ.val⁻¹ * g) ∈ K}
    have h1 : (∑' γ : Γ, Set.indicator {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} (fun _ => (1 : ENNReal)) g) = (Q.encard : ENNReal) := by
      rw [← ENNReal.tsum_set_one, tsum_subtype Q (fun _ => (1 : ENNReal))]
      rfl
    rw [h1]
    by_cases hg : g ∈ E s
    · rw [Set.indicator_of_mem hg]
      obtain ⟨γ0, hγ0, k, hk, rfl⟩ := (hEmem s g).mp hg
      let e : {γ : Γ // s⁻¹ * γ.val * s ∈ K} ≃ Q :=
        { toFun := fun γ => ⟨⟨γ0, hγ0⟩ * γ.1⁻¹, by
            change s⁻¹ * ((γ0 * γ.1.val⁻¹)⁻¹ * (γ0 * s * k)) ∈ K
            rw [show s⁻¹ * ((γ0 * γ.1.val⁻¹)⁻¹ * (γ0 * s * k)) = (s⁻¹ * γ.1.val * s) * k by group]
            exact K.mul_mem γ.2 hk⟩
          invFun := fun γ => ⟨γ.1⁻¹ * ⟨γ0, hγ0⟩, by
            have h2 : s⁻¹ * (γ.1.val⁻¹ * (γ0 * s * k)) ∈ K := γ.2
            change s⁻¹ * (γ.1.val⁻¹ * γ0) * s ∈ K
            rw [show s⁻¹ * (γ.1.val⁻¹ * γ0) * s = (s⁻¹ * (γ.1.val⁻¹ * (γ0 * s * k))) * k⁻¹ by group]
            exact K.mul_mem h2 (K.inv_mem hk)⟩
          left_inv := fun γ => Subtype.ext (by
            change (⟨γ0, hγ0⟩ * γ.1⁻¹ : Γ)⁻¹ * ⟨γ0, hγ0⟩ = γ.1
            group)
          right_inv := fun γ => Subtype.ext (by
            change (⟨γ0, hγ0⟩ : Γ) * (γ.1⁻¹ * ⟨γ0, hγ0⟩)⁻¹ = γ.1
            group) }
      haveI := hfin s
      haveI : Finite Q := Finite.of_equiv _ e
      have h3 : Q.encard = (Q.ncard : ℕ∞) := (Set.Finite.cast_ncard_eq (Set.toFinite Q)).symm
      have h4 : Q.ncard = m s := by
        rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr e).symm
      rw [h3, h4]
      rfl
    · rw [Set.indicator_of_notMem hg]
      have h2 : Q = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun γ hγ => hg ?_
        rw [hEu]; exact Set.mem_iUnion.mpr ⟨γ, hγ⟩
      rw [h2, Set.encard_empty]; rfl
  have hkey : ∀ s, μ (K : Set G) = (m s : ENNReal) * (μ.restrict D) (E s) := by
    intro s
    have h1 : μ (K : Set G) = μ ((fun g => s⁻¹ * g) ⁻¹' (K : Set G)) := (MeasureTheory.measure_preimage_mul μ s⁻¹ (K : Set G)).symm
    rw [h1, hD.measure_eq_tsum]
    have h2 : ∀ γ : Γ, (∫⁻ g in D, Set.indicator {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} (fun _ => (1 : ENNReal)) g ∂μ) =
        (μ.restrict D) {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} := fun γ => by
      rw [MeasureTheory.lintegral_indicator_const (hTo s γ).measurableSet, one_mul]
    have h3 := MeasureTheory.lintegral_tsum (μ := μ.restrict D)
      (f := fun (γ : Γ) (g : G) => Set.indicator {g : G | s⁻¹ * (γ.val⁻¹ * g) ∈ K} (fun _ => (1 : ENNReal)) g)
      (fun γ => (measurable_const.indicator (hTo s γ).measurableSet).aemeasurable)
    rw [MeasureTheory.lintegral_congr (hcount s), MeasureTheory.lintegral_indicator_const (hEo s).measurableSet] at h3
    rw [h3]
    refine tsum_congr fun γ => ?_
    rw [h2, MeasureTheory.Measure.restrict_apply (hTo s γ).measurableSet]
    congr 2
    ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  have hEfin : ∀ s, (μ.restrict D) (E s) ≠ ⊤ := fun s h => by
    have h1 := hkey s
    rw [h, ENNReal.mul_top (Nat.cast_ne_zero.mpr (hmpos s).ne')] at h1
    exact hKc.measure_lt_top.ne h1
  have hEval : ∀ s, (((μ.restrict D) (E s)).toReal : ℂ) = ((μ (K : Set G)).toReal : ℂ) / (m s : ℂ) := fun s => by
    have h1 := congrArg ENNReal.toReal (hkey s)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    have h2 : (m s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hmpos s).ne'
    rw [eq_div_iff h2, h1, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]
  have hEC : ∀ g, ∃ c ∈ C, E c = E g := fun g => by
    obtain ⟨γ, c, hc, h⟩ := hcov g
    exact ⟨c, hc, (hEeq c g ((hEmem c g).mpr ⟨γ.1, γ.2, 1, K.one_mem, by rw [mul_one]; exact h⟩)).symm⟩
  have hrange : (Set.range E).Finite := by
    obtain ⟨t, ht⟩ := hCc.elim_finite_subcover E hEo fun c _ => Set.mem_iUnion.mpr ⟨c, hEself c⟩
    refine (t.finite_toSet.image E).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨c, hc, h⟩ := hEC g
    obtain ⟨s, hs, hcs⟩ := Set.mem_iUnion₂.mp (ht hc)
    exact ⟨s, hs, (hEeq s c hcs).symm.trans h⟩
  let r : Set G → G := fun Y => if h : ∃ c ∈ C, E c = Y then h.choose else 1
  have hr : ∀ g, r (E g) ∈ C ∧ E (r (E g)) = E g := fun g => by
    have h1 : r (E g) = (hEC g).choose := dif_pos (hEC g)
    rw [h1]; exact (hEC g).choose_spec
  let S : Finset G := hrange.toFinset.image r
  have hSmem : ∀ g, r (E g) ∈ S := fun g => Finset.mem_image_of_mem r (hrange.mem_toFinset.mpr ⟨g, rfl⟩)
  have hSr : ∀ s ∈ S, r (E s) = s ∧ s ∈ C := fun s hs => by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨g, rfl⟩ := hrange.mem_toFinset.mp hY
    rw [(hr g).2]; exact ⟨rfl, (hr g).1⟩
  have hSu : ∀ g, ∀ s ∈ S, g ∈ E s → s = r (E g) := fun g s hs h => by
    rw [hEeq s g h, (hSr s hs).1]
  refine ⟨S, fun s hs => (hSr s hs).2, fun g => ⟨⟨r (E g), hSmem g⟩, ?_, fun s hs => Subtype.ext (hSu g s.1 s.2 hs)⟩, hmpos, fun f hf => ?_⟩
  · change g ∈ E (r (E g))
    rw [(hr g).2]; exact hEself g
  · have hfE : ∀ s, ∀ g ∈ E s, f g = f s := fun s g hg => by
      obtain ⟨γ, hγ, k, hk, rfl⟩ := (hEmem s g).mp hg
      exact hf ⟨γ, hγ⟩ ⟨k, hk⟩ s
    have hsum : f = fun g => ∑ s ∈ S, Set.indicator (E s) (fun _ => f s) g := by
      funext g
      rw [Finset.sum_eq_single_of_mem (r (E g)) (hSmem g) fun s hs hne => Set.indicator_of_notMem (fun h => hne (hSu g s hs h)) _]
      have h1 : g ∈ E (r (E g)) := by rw [(hr g).2]; exact hEself g
      rw [Set.indicator_of_mem h1]
      exact hfE _ _ h1
    have hint : ∀ s, MeasureTheory.Integrable (Set.indicator (E s) (fun _ => f s)) (μ.restrict D) := fun s =>
      (MeasureTheory.integrable_indicator_iff (hEo s).measurableSet).mpr (MeasureTheory.integrableOn_const (hEfin s))
    constructor
    · rw [hsum]
      exact MeasureTheory.integrable_finsetSum _ fun s _ => hint s
    · conv_lhs => rw [hsum]
      rw [MeasureTheory.integral_finsetSum _ fun s _ => hint s]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MeasureTheory.integral_indicator_const _ (hEo s).measurableSet, ← hEval s]
      exact Complex.real_smul
