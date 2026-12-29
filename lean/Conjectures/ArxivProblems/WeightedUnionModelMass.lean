import Mathlib

theorem Conjectures.ArxivProblems.WeightedUnionModelMass : (∀ (n s q j : ℕ) (P : Finset ℕ) (w : ℕ → ℝ),
    let U := (Finset.range n).powerset
    let B := fun (P : Finset ℕ) (j : ℕ) =>
      U.filter (fun X => (X \ P).card ≤ j)
    let ok := fun F : Finset (Finset ℕ) => F ⊆ U ∧
      ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) →
        (Finset.univ.biUnion X).card ≤ q
    let m := fun F : Finset (Finset ℕ) => ∑ X ∈ F, w X.card
    let u := fun (p j : ℕ) =>
      ∑ X ∈ (Finset.range p).powerset, w (X.card + j)
    (P.card + s * j = q → ok (B P j)) ∧
    (P ⊆ Finset.range n →
      m (B P j) = ∑ i ∈ Finset.range (j + 1),
        ((n - P.card).choose i : ℝ) * u P.card i) ∧
    ((∀ a, 0 ≤ w a) → ∀ F G : Finset (Finset ℕ), F ⊆ G →
      (∀ X ∈ G, 0 < w X.card → X ∈ F) → m F = m G)) := by
  classical
  intro n s q j P w U B ok m u
  refine ⟨?_,?_,?_⟩
  · intro hq
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro X hX
    have hle : Finset.univ.biUnion X ⊆ P ∪ Finset.univ.biUnion (fun i => X i \ P) := by
      intro t ht
      obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ht
      by_cases hp : t ∈ P
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨h,hp⟩⟩)
    have hsum : (Finset.univ.biUnion (fun i => X i \ P)).card ≤ s * j := by
      apply Finset.card_biUnion_le.trans
      have e : ∑ _i : Fin s, j = s*j := by simp
      rw [← e]
      exact Finset.sum_le_sum fun i _ => (Finset.mem_filter.mp (hX i)).2
    exact (Finset.card_le_card hle).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left hsum _).trans_eq hq))
  · intro hp
    let D := Finset.range n \ P
    have cardD : D.card = n-P.card := by
      unfold D
      rw [Finset.card_sdiff_of_subset hp,Finset.card_range]
    have allsum (S : Finset ℕ) (i : ℕ) :
        ∑ X ∈ S.powerset, w (X.card+i) =
          ∑ k ∈ Finset.range (S.card+1), (S.card.choose k : ℝ) * w (k+i) := by
      have he : Set.MapsTo Finset.card ↑S.powerset ↑(Finset.range (S.card+1)) :=
        fun X hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hx)))
      rw [← Finset.sum_fiberwise_of_maps_to he]
      apply Finset.sum_congr rfl
      intro k _
      have eq : S.powerset.filter (fun T => T.card = k) = S.powersetCard k := by
        ext X; simp [Finset.mem_powersetCard]
      rw [eq]
      calc
        _ = ∑ _X ∈ S.powersetCard k, w (k+i) := Finset.sum_congr rfl
          (fun X h => by rw [(Finset.mem_powersetCard.mp h).2])
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]
    have uu (i : ℕ) : ∑ X ∈ P.powerset, w (X.card+i) = u P.card i := by
      unfold u
      rw [allsum,allsum,Finset.card_range]
    have hm : Set.MapsTo (fun X : Finset ℕ => (X \ P).card) ↑(B P j) ↑(Finset.range (j+1)) :=
      fun X hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
    unfold m
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    apply Finset.sum_congr rfl
    intro i hi
    have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      _ = ∑ t ∈ D.powersetCard i ×ˢ P.powerset, w (t.2.card + i) := by
        refine Finset.sum_bij' (fun X _ => (X \ P, X ∩ P)) (fun t _ => t.1 ∪ t.2) ?_ ?_ ?_ ?_ ?_
        · intro X hx
          obtain ⟨h,he⟩ := Finset.mem_filter.mp hx
          have hX := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
          exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff hX (Finset.Subset.refl _),he⟩,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
        · rintro ⟨A,T⟩ ht
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp ht
          obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp ha
          have hb := Finset.mem_powerset.mp hb
          have e : (A ∪ T) \ P = A := by
            ext x
            have h1 : x ∈ A → x ∉ P := fun h => (Finset.mem_sdiff.mp (ha h)).2
            have h2 : x ∈ T → x ∈ P := fun h => hb h
            simp only [Finset.mem_sdiff,Finset.mem_union]
            tauto
          have sub : A ∪ T ⊆ Finset.range n := Finset.union_subset
            (ha.trans Finset.sdiff_subset) (hb.trans hp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,
            by rw [e,hc]; exact hij⟩,by rw [e,hc]⟩
        · intro X _
          change (X \ P) ∪ (X ∩ P) = X
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          tauto
        · rintro ⟨A,T⟩ ht
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp ht
          have ha := (Finset.mem_powersetCard.mp ha).1
          have hb := Finset.mem_powerset.mp hb
          apply Prod.ext <;> ext x <;>
            have h1 : x ∈ A → x ∉ P := fun h => (Finset.mem_sdiff.mp (ha h)).2 <;>
            have h2 : x ∈ T → x ∈ P := fun h => hb h <;>
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;> tauto
        · intro X hx
          have he : (X \ P).card = i := (Finset.mem_filter.mp hx).2
          have h := Finset.card_sdiff_add_card_inter X P
          exact congrArg w (show X.card = (X ∩ P).card + i by omega)
      _ = _ := by
        rw [Finset.sum_product]
        simp only [uu,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,cardD]
  · intro hw F G hsub hg
    refine Finset.sum_subset hsub ?_
    intro X hx hn
    exact le_antisymm (le_of_not_gt fun h => hn (hg X hx h)) (hw _)
