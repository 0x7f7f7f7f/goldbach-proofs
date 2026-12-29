import Mathlib

theorem Conjectures.LanglandsBridges.OperHeightKernelLift : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R] (u : R) (n : ℕ)
      (ι : Fin (n + 1) → Type)
      (L : ∀ j : Fin n, (ι j.castSucc → R) →ₗ[R] (ι j.succ → R))
      (F : ∀ i : Fin (n + 1), (ι 0 → R) →ₗ[R] (ι i → R)),
      u ≠ 0 →
      F 0 = LinearMap.id →
      (∀ j : Fin n, F j.succ = (L j).comp (F j.castSucc)) →
      let D : (∀ i : Fin (n + 1), ι i → R) → (∀ j : Fin n, ι j.succ → R) :=
        fun x j => L j (x j.castSucc) - u • x j.succ
      (∀ x, D x = 0 → ∀ i : Fin (n + 1), F i (x 0) = u ^ i.val • x i) ∧
      (∀ v : ι 0 → R, (∀ i : Fin (n + 1), ∃ z : ι i → R, F i v = u ^ i.val • z) →
        ∃! x, D x = 0 ∧ x 0 = v) ∧
      (∀ v : ι 0 → R, ∃! x, D x = 0 ∧ x 0 = u ^ n • v) ∧
      ((IsUnit u ∨ ∀ j : Fin n, Function.Surjective (L j)) → Function.Surjective D)) := by

  classical
  intro R _ _ u n ι L F hu h0 hs D
  have cancel (i : Fin (n+1)) (k : ℕ) {v w : ι i → R}
      (h : u^k • v = u^k • w) : v = w := by
    funext j
    exact mul_left_cancel₀ (pow_ne_zero k hu) (congrFun h j)
  have formula (x : ∀ i, ι i → R) (hx : D x = 0) (i : Fin (n+1)) :
      F i (x 0) = u ^ i.val • x i := by
    induction i using Fin.induction with
    | zero => simp [h0]
    | succ j ih =>
      have he : L j (x j.castSucc) = u • x j.succ :=
        sub_eq_zero.mp (congrFun hx j)
      rw [hs, LinearMap.comp_apply, ih, map_smul, he, smul_smul, Fin.val_succ, pow_succ]
      rfl
  have lift (v : ι 0 → R) (hv : ∀ i, ∃ z : ι i → R, F i v = u ^ i.val • z) :
      ∃! x, D x = 0 ∧ x 0 = v := by
    choose x hx using hv
    refine ⟨x, ⟨?_, by simpa [h0] using (hx 0).symm⟩, ?_⟩
    · funext j
      apply sub_eq_zero.mpr
      apply cancel j.succ j.val
      have he := hx j.succ
      rw [hs, LinearMap.comp_apply, hx j.castSucc, map_smul, Fin.val_succ, pow_succ,
        mul_smul] at he
      exact he
    · rintro y ⟨hy,hy0⟩
      funext i
      apply cancel i i.val
      rw [← formula y hy i, hy0, hx]
  refine ⟨formula, lift, ?_, ?_⟩
  · intro v
    apply lift
    intro i
    refine ⟨u^(n-i.val) • F i v, ?_⟩
    rw [map_smul, smul_smul, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]
  · intro h y
    rcases h with h|h
    · obtain ⟨a,ha⟩ := h
      let x : ∀ i, ι i → R := fun i => Fin.induction (motive := fun j => ι j → R)
        0 (fun j z => (↑a⁻¹ : R) • (L j z - y j)) i
      refine ⟨x, ?_⟩
      funext j
      change L j (x j.castSucc) - u • x j.succ = y j
      have he : x j.succ = (↑a⁻¹ : R) • (L j (x j.castSucc) - y j) := by
        unfold x
        rw [Fin.induction_succ]
      rw [he, ← ha, smul_smul, Units.mul_inv, one_smul, sub_sub_cancel]
    · choose p hp using fun j z => h j z
      let x : ∀ i, ι i → R := fun i => Fin.reverseInduction (motive := fun j => ι j → R)
        0 (fun j z => p j (y j + u • z)) i
      refine ⟨x, ?_⟩
      funext j
      change L j (x j.castSucc) - u • x j.succ = y j
      unfold x
      rw [Fin.reverseInduction_castSucc, hp, add_sub_cancel_right]
