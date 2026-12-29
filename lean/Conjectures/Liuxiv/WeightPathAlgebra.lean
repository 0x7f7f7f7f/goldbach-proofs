import Mathlib

theorem Conjectures.Liuxiv.WeightPathAlgebra : (∀ (K I S D : Type) [Field K] [Fintype I] [DecidableEq I]
  (χ : D → I → K) (r : S → Equiv.Perm I) (c : S → I → K),
  (∀ i j, i ≠ j → ∃ d, χ d i ≠ χ d j) →
  let step := fun i j => ∃ s, r s i = j ∧ c s i ≠ 0
  let T := fun s : S => Matrix.of fun j i : I => if r s i = j then c s i else 0
  let A := Algebra.adjoin K (Set.range (fun d => Matrix.diagonal (χ d)) ∪ Set.range T)
  ∀ M : Matrix I I K, M ∈ A ↔ ∀ i j, M j i ≠ 0 → Relation.ReflTransGen step i j) := by
  intro K I S D _ _ _ χ r c sep step T A M
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      intro i j hji
      rcases hx with ⟨d, rfl⟩ | ⟨s, rfl⟩
      · by_cases e : j = i
        · subst j; exact .refl
        · simp [e] at hji
      · change (if r s i = j then c s i else 0) ≠ 0 at hji
        split at hji
        · exact .single ⟨s, by assumption, hji⟩
        · contradiction
    | algebraMap a =>
      intro i j hji
      by_cases e : j = i
      · subst j; exact .refl
      · simp [Matrix.algebraMap_eq_diagonal, e] at hji
    | add x y _ _ hx hy =>
      intro i j hij
      by_cases h : x j i = 0
      · exact hy i j (by simpa [h] using hij)
      · exact hx i j h
    | mul x y _ _ hx hy =>
      intro i j hij
      rw [Matrix.mul_apply] at hij
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      exact (hy i l (right_ne_zero_of_mul hl)).trans (hx l j (left_ne_zero_of_mul hl))
  · intro h
    have diag (i : I) : Matrix.single i i (1 : K) ∈ A := by
      have aux (s : Finset I) (hs : i ∉ s) :
          ∃ f : I → K, Matrix.diagonal f ∈ A ∧ f i = 1 ∧ ∀ j ∈ s, f j = 0 := by
        induction s using Finset.induction_on with
        | empty => exact ⟨fun _ => 1, A.one_mem, rfl, by simp⟩
        | @insert j s hj ih =>
          simp only [Finset.mem_insert, not_or] at hs
          obtain ⟨f,hf,hi,hz⟩ := ih hs.2
          obtain ⟨d,hd⟩ := sep i j hs.1
          have hc : Matrix.diagonal (χ d) ∈ A := Algebra.subset_adjoin (.inl ⟨d,rfl⟩)
          have hu : Matrix.diagonal (fun _ : I => χ d j) ∈ A := A.algebraMap_mem (χ d j)
          have he := A.smul_mem (A.mul_mem hf (A.sub_mem hc hu)) (χ d i - χ d j)⁻¹
          rw [Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul] at he
          refine ⟨_,he,?_,?_⟩
          · simp [hi, sub_ne_zero.mpr hd]
          · intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk
            · simp
            · simp [hz k hk]
      obtain ⟨f,hf,hi,hz⟩ := aux (Finset.univ.erase i) (by simp)
      have eq : f = Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · simpa [hj] using hz j (by simp [hj])
      rwa [eq, Matrix.diagonal_single] at hf
    have path (i j) (p : Relation.ReflTransGen step i j) :
        Matrix.single j i (1 : K) ∈ A := by
      induction p with
      | refl => exact diag i
      | @tail j l _ edge ih =>
        obtain ⟨s,rfl,hs⟩ := edge
        have ht : T s ∈ A := Algebra.subset_adjoin (.inr ⟨s,rfl⟩)
        have he := A.smul_mem (A.mul_mem (A.mul_mem (diag (r s j)) ht) ih) (c s j)⁻¹
        simpa [Matrix.single_mul_mul_single, Matrix.smul_single, T, hs] using he
    rw [Matrix.matrix_eq_sum_single M]
    refine A.sum_mem (fun j _ => A.sum_mem (fun i _ => ?_))
    by_cases e : M j i = 0
    · simp [e]
    · simpa [Matrix.smul_single] using A.smul_mem (path i j (h i j e)) (M j i)
