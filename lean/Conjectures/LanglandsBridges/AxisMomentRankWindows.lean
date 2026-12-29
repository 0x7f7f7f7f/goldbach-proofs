import Mathlib

open Module Finset

theorem Conjectures.LanglandsBridges.AxisMomentRankWindows : (
by
  classical
  exact
    ∀ (K : Type*) [Field K] (H : Type*) [AddCommGroup H] [Module K H]
      [FiniteDimensional K H] (a : K) (D : ℕ → ℕ → Module.End K H),
      D 0 0 = 1 →
      (∀ i j : ℕ, a • D (i + 1) j + D i (j + 1) = D i j) →
      let r := fun i j : ℕ => Module.finrank K (LinearMap.range (D i j))
      (∀ m : ℕ, Module.finrank K H ≤ ∑ i ∈ Finset.range (m + 1), r i (m - i)) ∧
      (∀ m : ℕ, 0 < m →
        Module.finrank K H ≤ ∑ i ∈ Finset.Ico m (2 * m), (r i 0 + r 0 i)) ∧
      (0 < Module.finrank K H →
        ((∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ D i 0 ≠ 0) ∨
         (∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ D 0 i ≠ 0)))
) := by
  classical
  intro K _ H _ _ _ a D h0 h r
  have supBound (S : Finset ℕ) (F : ℕ → Submodule K H) :
      finrank K ↥(S.sup F : Submodule K H) ≤ ∑ i ∈ S, finrank K (F i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sup_insert,sum_insert hi]
      apply le_trans _ (Nat.add_le_add_left ih (finrank K (F i)))
      exact le_of_le_of_eq (Nat.le_add_right _ _) (Submodule.finrank_sup_add_finrank_inf_eq (F i) (S.sup F))
  have recu (i j) (x : H) : a • D (i+1) j x + D i (j+1) x = D i j x :=
    DFunLike.congr_fun (h i j) x
  have one (m) : finrank K H ≤ ∑ i ∈ range (m+1), r i (m-i) := by
    let F := fun i => LinearMap.range (D i (m-i))
    let V := (range (m+1)).sup F
    have aux (l i j : ℕ) (hl : i+j+l=m) (x : H) : D i j x ∈ V := by
      induction l generalizing i j with
      | zero =>
        have hle : F i ≤ V := le_sup (mem_range.mpr (by omega))
        rw [show j=m-i by omega]
        exact hle (show D i (m-i) x ∈ F i from ⟨x,rfl⟩)
      | succ l ih =>
        rw [← recu]
        exact V.add_mem (V.smul_mem _ (ih _ _ (by omega))) (ih _ _ (by omega))
    have ht : V = ⊤ := eq_top_iff.mpr (by
      intro x _
      simpa only [h0,one_apply_eq_self] using aux m 0 0 (by omega) x)
    have hle := supBound (range (m+1)) F
    change finrank K V ≤ _ at hle
    rw [ht,finrank_top] at hle
    exact hle
  have two (m : ℕ) (hm : 0 < m) :
      finrank K H ≤ ∑ i ∈ Ico m (2*m), (r i 0 + r 0 i) := by
    let F := fun i => LinearMap.range (D i 0) ⊔ LinearMap.range (D 0 i)
    let V := (Ico m (2*m)).sup F
    have east (i j : ℕ) (hi : m ≤ i) (hl : i+j < 2*m) (x : H) : D i j x ∈ V := by
      induction j generalizing i with
      | zero =>
        have hle : F i ≤ V := le_sup (mem_Ico.mpr ⟨hi,by omega⟩)
        exact hle (Submodule.mem_sup_left (show D i 0 x ∈ LinearMap.range (D i 0) from ⟨x,rfl⟩))
      | succ j ih =>
        rw [eq_sub_of_add_eq' (recu i j x)]
        exact V.sub_mem (ih i hi (by omega)) (V.smul_mem _ (ih (i+1) (by omega) (by omega)))
    have north (i j : ℕ) (hj : m ≤ j) (hl : i+j < 2*m) (x : H) (ha : a ≠ 0) :
        D i j x ∈ V := by
      induction i generalizing j with
      | zero =>
        have hle : F j ≤ V := le_sup (mem_Ico.mpr ⟨hj,by omega⟩)
        exact hle (Submodule.mem_sup_right (show D 0 j x ∈ LinearMap.range (D 0 j) from ⟨x,rfl⟩))
      | succ i ih =>
        have hs : a • D (i+1) j x ∈ V := by
          rw [eq_sub_of_add_eq (recu i j x)]
          exact V.sub_mem (ih j hj (by omega)) (ih (j+1) (by omega) (by omega))
        simpa only [inv_smul_smul₀ ha] using V.smul_mem a⁻¹ hs
    by_cases ha : a = 0
    · have same (k : ℕ) : D 0 k = D 0 0 := by
        induction k with
        | zero => rfl
        | succ k ih => simpa [ha,ih] using h 0 k
      have hm' : r 0 m = finrank K H := by
        unfold r
        rw [same m,h0]
        change finrank K ↥(LinearMap.range (LinearMap.id : H →ₗ[K] H)) = _
        rw [LinearMap.range_id,finrank_top]
      exact le_trans (by rw [← hm']; exact Nat.le_add_left _ _)
        (single_le_sum (f:=fun i => r i 0 + r 0 i) (fun _ _ => Nat.zero_le _)
          (mem_Ico.mpr (show m ≤ m ∧ m < 2*m by omega)))
    have aux (l i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (hl : i+j+l=2*m)
        (hl' : 0 < l) (x : H) : D i j x ∈ V := by
      induction l generalizing i j with
      | zero => omega
      | succ l ih =>
        by_cases hi' : i=m
        · exact east _ _ hi'.ge (by omega) _
        by_cases hj' : j=m
        · exact north _ _ hj'.ge (by omega) _ ha
        rw [← recu]
        exact V.add_mem (V.smul_mem _ (ih _ _ (by omega) (by omega) (by omega) (by omega)))
          (ih _ _ (by omega) (by omega) (by omega) (by omega))
    have ht : V = ⊤ := eq_top_iff.mpr (by
      intro x _
      simpa only [h0,one_apply_eq_self] using aux (2*m) 0 0 (by omega) (by omega) (by omega) (by omega) x)
    have hle := supBound (Ico m (2*m)) F
    change finrank K V ≤ _ at hle
    rw [ht,finrank_top] at hle
    refine hle.trans (sum_le_sum (fun i _ => ?_))
    exact le_of_le_of_eq (Nat.le_add_right _ _)
      (Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (D i 0)) (LinearMap.range (D 0 i)))
  refine ⟨one,two,?_⟩
  intro hp
  by_contra! hbad
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hbad
  let m := i+j+1
  have hb := two m (by unfold m; omega)
  have hz : ∑ k ∈ Ico m (2*m), (r k 0 + r 0 k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have h := (mem_Ico.mp hk).1
    unfold m at h
    simp [r,hi k (by omega),hj k (by omega)]
  omega

