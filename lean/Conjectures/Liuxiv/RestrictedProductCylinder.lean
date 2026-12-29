import Mathlib

open MeasureTheory
open scoped ENNReal

private theorem normalizedCylinder29 {X : Type} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [μ.IsHaarMeasure] [ν.IsMulLeftInvariant] (B : Set X)
    (hc : IsCompact B) (ho : IsOpen B) (hne : B.Nonempty)
    (hm : μ B = 1) (hn : ν B = 1) : ν = μ := by
  have hi : (interior B).Nonempty := by rwa [ho.interior_eq]
  letI : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν B hc hi
      (by simp [hn]) (by simp [hn])
  let K : TopologicalSpace.PositiveCompacts X := ⟨⟨B,hc⟩,hi⟩
  exact ((Measure.haarMeasure_eq_iff K ν).mpr hn).symm.trans
    ((Measure.haarMeasure_eq_iff K μ).mpr hm)

set_option maxHeartbeats 3600000 in

theorem Conjectures.Liuxiv.RestrictedProductCylinder : (∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (K : ∀ i, Subgroup (G i)) (μ : ∀ i, MeasureTheory.Measure (G i))
  [∀ i, (μ i).IsHaarMeasure],
  (∀ i, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i)) ∧
    μ i (K i : Set (G i)) = 1) →
  let X := fun S : Finset I => ∀ i : S, G i.val
  let box := fun S => {x : X S | ∀ i, x i ∈ K i.val}
  let liftSet := fun (S T : Finset I) (h : S ⊆ T) (U : Set (X S)) =>
    {x : X T | (fun i : S => x ⟨i.val, h i.property⟩) ∈ U ∧
      ∀ j : T, j.val ∉ S → x j ∈ K j.val}
  let prod := fun S : Finset I => MeasureTheory.Measure.pi (fun i : S => μ i.val)
  let compatible := fun ν : ∀ S, MeasureTheory.Measure (X S) =>
    ∀ S T (h : S ⊆ T) (U : Set (X S)), MeasurableSet U → ν T (liftSet S T h U) = ν S U
  compatible prod ∧ prod ∅ (box ∅) = 1 ∧ (∀ S, (prod S).IsHaarMeasure) ∧
    ∀ ν : ∀ S, MeasureTheory.Measure (X S), compatible ν → ν ∅ (box ∅) = 1 →
      (∀ S, (ν S).IsMulLeftInvariant) → ν = prod) := by
  classical
  intro I G _ _ _ _ _ _ _ _ K μ _ hK X box liftSet prod compatible
  have hbox (S : Finset I) :
      box S = Set.pi Set.univ (fun i : S => (K i.val : Set (G i.val))) := by
    ext x
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ _)⟩
  have hopen (S : Finset I) : IsOpen (box S) := by
    rw [hbox]
    exact isOpen_set_pi (Set.finite_univ) (fun i _ => (hK i.val).2.1)
  have hone (S : Finset I) : prod S (box S) = 1 := by
    rw [hbox]
    dsimp only [prod]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ => (hK i.val).2.2
  have hhaar (S : Finset I) : (prod S).IsHaarMeasure := by
    dsimp only [prod]
    infer_instance
  refine ⟨?_,hone ∅,hhaar,?_⟩
  · intro S T h U hU
    let f := fun x : X T => fun i : S => x ⟨i.val,h i.property⟩
    let W := {x : X T | ∀ j : T, j.val ∉ S → x j ∈ K j.val}
    have hf : Measurable f := by
      exact Measurable.of_eval fun i => measurable_pi_apply (X := fun j : T => G j.val)
        (⟨i.val,h i.property⟩ : T)
    have key : prod S = ((prod T).restrict W).map f := by
      dsimp only [prod]
      apply Measure.pi_eq
      intro s hs
      have hm : MeasurableSet (Set.pi Set.univ s) :=
        MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
      rw [Measure.map_apply hf hm, Measure.restrict_apply (hf hm)]
      let t := fun j : T =>
        if hj : j.val ∈ S then s ⟨j.val,hj⟩ else (K j.val : Set (G j.val))
      have he : f ⁻¹' (Set.pi Set.univ s) ∩ W = Set.pi Set.univ t := by
        ext x
        constructor
        · rintro ⟨hx,hx'⟩ j _
          by_cases hj : j.val ∈ S
          · dsimp only [t]
            rw [dif_pos hj]
            exact hx (⟨j.val,hj⟩ : S) (Set.mem_univ _)
          · dsimp only [t]
            rw [dif_neg hj]
            exact hx' j hj
        · intro hx
          constructor
          · intro i _
            have hi := hx (⟨i.val,h i.property⟩ : T) (Set.mem_univ _)
            dsimp only [t] at hi
            rw [dif_pos i.property] at hi
            exact hi
          · intro j hj
            have hj' := hx j (Set.mem_univ _)
            dsimp only [t] at hj'
            rw [dif_neg hj] at hj'
            exact hj'
      rw [he, Measure.pi_pi]
      let a := fun i : I => if hi : i ∈ S then μ i (s ⟨i,hi⟩) else (1 : ℝ≥0∞)
      calc
        _ = ∏ i : T, a i.val := by
          refine Finset.prod_congr rfl ?_
          intro i _
          by_cases hi : i.val ∈ S
          · simp only [a,t,dif_pos hi]
          · simp only [a,t,dif_neg hi,(hK i.val).2.2]
        _ = ∏ i ∈ T, a i := Finset.prod_coe_sort T a
        _ = ∏ i ∈ S, a i := by
          symm
          refine Finset.prod_subset h ?_
          intro i _ hi
          simp only [a,dif_neg hi]
        _ = ∏ i : S, a i.val := (Finset.prod_coe_sort S a).symm
        _ = _ := by
          refine Finset.prod_congr rfl ?_
          intro i _
          simp only [a,dif_pos i.property]
    rw [key, Measure.map_apply hf hU, Measure.restrict_apply (hf hU)] <;> rfl
  · intro ν hn h0 hleft
    funext S
    have e : liftSet ∅ S (Finset.empty_subset S) (box ∅) = box S := by
      ext x
      constructor
      · intro h i
        exact h.2 i (Finset.notMem_empty _)
      · intro h
        exact ⟨fun i => (Finset.notMem_empty i.val i.property).elim,fun i _ => h i⟩
    have mass := hn ∅ S (Finset.empty_subset S) (box ∅) (hopen ∅).measurableSet
    rw [e,h0] at mass
    letI : (ν S).IsMulLeftInvariant := hleft S
    letI : (prod S).IsHaarMeasure := hhaar S
    exact normalizedCylinder29 (prod S) (ν S) (box S)
      (isCompact_pi_infinite (s := fun i : S => (K i.val : Set (G i.val)))
        (fun i => (hK i.val).1))
      (hopen S) ⟨1,fun i => (K i.val).one_mem⟩ (hone S) mass

