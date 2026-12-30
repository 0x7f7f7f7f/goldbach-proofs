import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubeFilteredLifts : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Fintype I]
      (r : I → ℕ) (v : I → V) (c : I → Module.Dual k V),
      (∀ i, c i (v i) ≠ 0) →
      (∀ i j, r j ≤ r i → i ≠ j → c i (v j) = 0) →
      ∃ p : V →ₗ[k] (I → k), (∀ x : I → k, p (∑ i, x i • v i) = x) ∧
        (∀ n : ℕ, ∀ x : V, (∀ i, n < r i → c i x = 0) →
          ∀ i, n < r i → p x i = 0)) := by
  intro k V I _ _ _ _ r v c hd ht
  obtain ⟨M, hM⟩ : ∃ M : (I → k) →ₗ[k] (I → k), ∀ x i, M x i = ∑ j, x j * c i (v j) := by
    refine ⟨LinearMap.pi fun i => (c i).comp (Fintype.linearCombination k v), fun x i => ?_⟩
    change c i (Fintype.linearCombination k v x) = _
    rw [Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have key : ∀ (y : I → k) (m : ℕ) (i : I), Finset.univ.sup r - r i ≤ m →
      (∀ j, r i ≤ r j → M y j = 0) → y i = 0 := by
    intro y m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi hz
      have h1 := hz i le_rfl
      rw [hM, Finset.sum_eq_single i] at h1
      · exact (mul_eq_zero.mp h1).resolve_right (hd i)
      · intro j _ hj
        by_cases hr : r j ≤ r i
        · rw [ht i j hr hj.symm, mul_zero]
        · have h2 : r j ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ j)
          rw [ih (Finset.univ.sup r - r j) (by omega) j le_rfl (fun l hl => hz l (by omega)), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    funext i
    exact key y _ i le_rfl fun j _ => by rw [hy]; rfl
  obtain ⟨e, he⟩ : ∃ e : (I → k) ≃ₗ[k] (I → k), ∀ x, e x = M x :=
    ⟨LinearEquiv.ofInjectiveEndo M hinj, fun x => rfl⟩
  refine ⟨e.symm.toLinearMap.comp (LinearMap.pi c), fun x => ?_, fun n x h i hi => ?_⟩
  · change e.symm _ = x
    rw [LinearEquiv.symm_apply_eq, he]
    funext i
    rw [hM, LinearMap.pi_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  · refine key _ _ i le_rfl fun j hj => ?_
    have h1 : M (e.symm (LinearMap.pi c x)) = LinearMap.pi c x := by
      rw [← he, LinearEquiv.apply_symm_apply]
    change M (e.symm (LinearMap.pi c x)) j = 0
    rw [h1]
    exact h j (by omega)
