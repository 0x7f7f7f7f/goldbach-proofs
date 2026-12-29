import Mathlib

theorem Conjectures.LanglandsBridges.TameTwistMovingCutUnion : (by
  classical
  exact
    ∀ (G S K : Type) [AddCommGroup G] [AddCommGroup S] [AddCommGroup K]
      (g : G →+ K) (s : S →+ K) (R : Set (G × G)) (L : Set (S × S)),
      let rel := AddSubgroup.closure
        (((fun x : G × G => g x.1 - g x.2) '' R) ∪
         ((fun x : S × S => s x.1 - s x.2) '' L))
      ∀ (A T : Type) [TopologicalSpace T] (cls : A → K) (sum : A → A → A)
        (rank : A → T → ℤ → ℕ),
        let supp := fun X : A => closure {z : T | ∃ i, rank X z i ≠ 0}
        (∀ X Y, cls (sum X Y) = cls X + cls Y) →
        (∀ X Y z i, rank (sum X Y) z i = rank X z i + rank Y z i) →
        (∀ X Y, (cls X - cls Y ∈ rel → supp X = supp Y)) →
        ∀ (J : Type) [Fintype J] (P E D B : J → A)
          (a b : J → G) (u v : J → S) (x y : J → K),
          (∀ i, (a i,b i) ∈ R) → (∀ i, (u i,v i) ∈ L) →
          (∀ i, cls (P i) = g (a i) - s (u i)) →
          (∀ i, cls (E i) = (g (b i) + (x i - x i)) - (s (v i) + (y i - y i))) →
          (∀ i, cls (E i) = cls (D i) + cls (B i)) →
          (∀ i, cls (P i) - cls (sum (D i) (B i)) ∈ rel ∧
            supp (P i) = supp (sum (D i) (B i)) ∧
            supp (P i) = supp (D i) ∪ supp (B i)) ∧
          ((⋃ i, supp (P i)) = (⋃ i, supp (D i)) ∪ (⋃ i, supp (B i))) ∧
          (closure {z : T | ∃ i j, rank (P i) z j ≠ 0} =
            closure {z : T | ∃ i j, rank (D i) z j ≠ 0} ∪
            closure {z : T | ∃ i j, rank (B i) z j ≠ 0})) := by

  classical
  intro G S K _ _ _ g s R L rel A T _ cls sum rank supp hcls hrank hsupp J _ P E D B a b u v x y ha hu hP hE hEsum
  have hmem : ∀ i, cls (P i) - cls (sum (D i) (B i)) ∈ rel := by
    intro i
    have hg : g (a i) - g (b i) ∈ rel :=
      AddSubgroup.subset_closure (Or.inl ⟨(a i, b i), ha i, rfl⟩)
    have hs : s (u i) - s (v i) ∈ rel :=
      AddSubgroup.subset_closure (Or.inr ⟨(u i, v i), hu i, rfl⟩)
    rw [hP i, hcls (D i) (B i), ← hEsum i, hE i]
    have hdiff :
        g (a i) - s (u i) - ((g (b i) + (x i - x i)) - (s (v i) + (y i - y i)))
          = (g (a i) - g (b i)) - (s (u i) - s (v i)) := by
      abel
    rw [hdiff]
    exact rel.sub_mem hg hs
  have hPi_sum : ∀ i, supp (P i) = supp (sum (D i) (B i)) := by
    intro i
    exact hsupp (P i) (sum (D i) (B i)) (hmem i)
  have hPi_union : ∀ i, supp (P i) = supp (D i) ∪ supp (B i) := by
    intro i
    have hset :
        {z : T | ∃ j, rank (sum (D i) (B i)) z j ≠ 0}
          = {z : T | ∃ j, rank (D i) z j ≠ 0} ∪
            {z : T | ∃ j, rank (B i) z j ≠ 0} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        rw [hrank (D i) (B i) z j] at hj
        by_cases hD : rank (D i) z j = 0
        · refine Or.inr ⟨j, ?_⟩
          intro hB
          apply hj
          rw [hD, hB, add_zero]
        · exact Or.inl ⟨j, hD⟩
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact ⟨j, by rw [hrank]; omega⟩
        · exact ⟨j, by rw [hrank]; omega⟩
    calc
      supp (P i) = supp (sum (D i) (B i)) := hPi_sum i
      _ = closure {z : T | ∃ j, rank (sum (D i) (B i)) z j ≠ 0} := rfl
      _ = closure ({z : T | ∃ j, rank (D i) z j ≠ 0} ∪
            {z : T | ∃ j, rank (B i) z j ≠ 0}) := by rw [hset]
      _ = closure {z : T | ∃ j, rank (D i) z j ≠ 0} ∪
            closure {z : T | ∃ j, rank (B i) z j ≠ 0} := closure_union
      _ = supp (D i) ∪ supp (B i) := rfl
  have hunion : (⋃ i, supp (P i)) =
      (⋃ i, supp (D i)) ∪ (⋃ i, supp (B i)) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, h⟩
      rw [hPi_union i] at h
      rcases h with hD | hB
      · exact Or.inl ⟨i, hD⟩
      · exact Or.inr ⟨i, hB⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, by rw [hPi_union i]; exact Or.inl h⟩
      · exact ⟨i, by rw [hPi_union i]; exact Or.inr h⟩
  have hcl : ∀ (F : J → A),
      closure {z : T | ∃ i j, rank (F i) z j ≠ 0} = ⋃ i, supp (F i) := by
    intro F
    calc
      closure {z : T | ∃ i j, rank (F i) z j ≠ 0}
          = closure (⋃ i, {z : T | ∃ j, rank (F i) z j ≠ 0}) := by
            congr 1
            ext z
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      _ = ⋃ i, closure {z : T | ∃ j, rank (F i) z j ≠ 0} :=
            closure_iUnion_of_finite _
      _ = ⋃ i, supp (F i) := rfl
  have hfinal :
      closure {z : T | ∃ i j, rank (P i) z j ≠ 0} =
        closure {z : T | ∃ i j, rank (D i) z j ≠ 0} ∪
        closure {z : T | ∃ i j, rank (B i) z j ≠ 0} := by
    rw [hcl P, hunion, ← hcl D, ← hcl B]
  exact ⟨fun i => ⟨hmem i, hPi_sum i, hPi_union i⟩, hunion, hfinal⟩
