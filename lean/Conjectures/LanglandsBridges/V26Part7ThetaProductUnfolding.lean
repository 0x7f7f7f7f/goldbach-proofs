import Mathlib

theorem Conjectures.LanglandsBridges.V26Part7ThetaProductUnfolding : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] [DecidableEq I] (X : I → Type)
      [∀ i, MeasurableSpace (X i)] (μ : ∀ i, MeasureTheory.Measure (X i))
      [∀ i, MeasureTheory.SigmaFinite (μ i)]
      (W : (∀ i, X i) → ℂ) (k : ∀ i, X i → ℂ)
      (C : ∀ i, Set (X i)) (a : I → ℂ) (w : ℂ),
      (∀ i, MeasurableSet (C i) ∧ μ i (C i) ≠ 0 ∧ μ i (C i) ≠ ⊤) →
      w ≠ 0 → (∀ x, (∀ i, x i ∈ C i) → W x = w) →
      let e := fun i => (C i).indicator (fun _ => (1 : ℂ))
      let F := fun S : Finset I => fun x : ∀ i, X i =>
        W x * ∏ i, (if i ∈ S then k i (x i) else e i (x i))
      (∀ S, MeasureTheory.Integrable (F S) (MeasureTheory.Measure.pi μ)) →
      (∀ i x, (∫ y, W (Function.update x i y) * k i y ∂(μ i)) =
        a i * ∫ y, W (Function.update x i y) * e i y ∂(μ i)) →
      (∫ x, F ∅ x ∂(MeasureTheory.Measure.pi μ)) ≠ 0 ∧
        ∀ S, (∫ x, F S x ∂(MeasureTheory.Measure.pi μ)) =
          (∏ i ∈ S, a i) * w * ∏ i, ((μ i (C i)).toReal : ℂ)) := by
  classical
  intro I _ _ X _ μ _ W k C a w hC hw hW e F hF hk
  have hne : ∀ i, (C i).Nonempty := fun i => by
    rcases (C i).eq_empty_or_nonempty with h | h
    · exact absurd (by rw [h, MeasureTheory.measure_empty]) (hC i).2.1
    · exact h
  have base : (∫ x, F ∅ x ∂(MeasureTheory.Measure.pi μ)) =
      w * ∏ i, ((μ i (C i)).toReal : ℂ) := by
    have h1 : ∀ x, F ∅ x = w * ∏ i, e i (x i) := by
      intro x
      have h2 : F ∅ x = W x * ∏ i, e i (x i) := by
        change W x * ∏ i, (if i ∈ (∅ : Finset I) then k i (x i) else e i (x i)) = _
        congr 1
      rw [h2]
      by_cases hx : ∀ i, x i ∈ C i
      · rw [hW x hx]
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        have h3 : ∏ i, e i (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
        rw [h3, mul_zero, mul_zero]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h4 := MeasureTheory.integral_indicator_const (μ := μ i) (1:ℂ) (hC i).1
    refine h4.trans ?_
    rw [Complex.real_smul, mul_one]; rfl
  have fub : ∀ i, ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : MeasureTheory.Measure Y)
      (c : Y → ∀ i, X i), ∀ G : (∀ i, X i) → ℂ,
      MeasureTheory.Integrable G (MeasureTheory.Measure.pi μ) →
      ∫ x, G x ∂(MeasureTheory.Measure.pi μ) =
        ∫ y, ∫ t, G (Function.update (c y) i t) ∂(μ i) ∂ν := by
    intro i
    let E := MeasurableEquiv.piEquivPiSubtypeProd X (fun j => j = i)
    let c : (∀ j : {j // ¬ j = i}, X j) → ∀ j, X j := fun y j =>
      if h : j = i then (hne j).some else y ⟨j, h⟩
    refine ⟨∀ j : {j // ¬ j = i}, X j, inferInstance,
      MeasureTheory.Measure.pi fun j => μ j, c, ?_⟩
    intro G hG
    have hE : ∀ z, E.symm z = Function.update (c z.2) i (z.1 ⟨i, rfl⟩) := by
      intro z
      funext j
      by_cases h : j = i
      · subst h
        rw [Function.update_self]
        exact dif_pos rfl
      · rw [Function.update_of_ne h]
        have hc : c z.2 j = z.2 ⟨j, h⟩ := dif_neg h
        rw [hc]
        exact dif_neg h
    have mp := (MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ (fun j => j = i)).symm
    have h1 := mp.integral_comp' G
    rw [← h1]
    have hint := (mp.integrable_comp_emb E.symm.measurableEmbedding).mpr hG
    refine (MeasureTheory.integral_prod_symm _ hint).trans ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    let g : X i → ℂ := fun t => G (Function.update (c y) i t)
    have h3 : ∀ x : (∀ j : {j // j = i}, X j), G (E.symm (x, y)) = g (x ⟨i, rfl⟩) :=
      fun x => by rw [hE]
    have h4 : ∀ (_ : Fintype {j // j = i}), ∫ x : (∀ j : {j // j = i}, X j), G (E.symm (x, y))
        ∂(MeasureTheory.Measure.pi fun j : {j // j = i} => μ j) = ∫ t, g t ∂(μ i) := by
      intro inst
      have mu := MeasureTheory.measurePreserving_piUnique (fun j : {j // j = i} => μ j)
      have h2 : ∫ x : (∀ j : {j // j = i}, X j), g (x ⟨i, rfl⟩)
          ∂(MeasureTheory.Measure.pi fun j : {j // j = i} => μ j) = ∫ t, g t ∂(μ i) :=
        mu.integral_comp' g
      rw [← h2]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h3)
    exact h4 _
  have step : ∀ (S : Finset I) (i : I), i ∉ S →
      (∫ x, F (insert i S) x ∂(MeasureTheory.Measure.pi μ)) =
        a i * ∫ x, F S x ∂(MeasureTheory.Measure.pi μ) := by
    intro S i hi
    obtain ⟨Y, _, ν, c, h⟩ := fub i
    rw [h _ (hF _), h _ (hF _), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    let P : ℂ := ∏ j ∈ Finset.univ.erase i, (if j ∈ S then k j (c y j) else e j (c y j))
    have h1 : ∀ t, F (insert i S) (Function.update (c y) i t) =
        W (Function.update (c y) i t) * k i t * P := by
      intro t
      change W _ * ∏ j, _ = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        if_pos (Finset.mem_insert_self i S), Function.update_self, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hj']
      by_cases hs : j ∈ S
      · rw [if_pos hs, if_pos (Finset.mem_insert_of_mem hs)]
      · rw [if_neg hs, if_neg (fun h => (Finset.mem_insert.mp h).elim hj' hs)]
    have h2 : ∀ t, F S (Function.update (c y) i t) =
        W (Function.update (c y) i t) * e i t * P := by
      intro t
      change W _ * ∏ j, _ = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        if_neg hi, Function.update_self, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    change (∫ t, F (insert i S) (Function.update (c y) i t) ∂(μ i)) =
      a i * ∫ t, F S (Function.update (c y) i t) ∂(μ i)
    simp only [h1, h2]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const, hk i (c y), mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [base]
    refine mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr (hC i).2)
  · intro S
    induction S using Finset.induction_on with
    | empty => rw [base, Finset.prod_empty, one_mul]
    | insert i S hi ih => rw [step S i hi, ih, Finset.prod_insert hi]; ring
