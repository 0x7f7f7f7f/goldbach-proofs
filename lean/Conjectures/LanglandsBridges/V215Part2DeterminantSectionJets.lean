import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V215Part2DeterminantSectionJets : (by
  classical
  exact
    ∀ (r m : ℕ) (W : Submodule ℂ (Fin (r+1) → PowerSeries ℂ)),
      (Submodule.span (PowerSeries ℂ) (W : Set (Fin (r+1) → PowerSeries ℂ)) = ⊤) →
      (∀ A : Matrix (Fin (r+1)) (Fin (r+1)) (PowerSeries ℂ),
        (∀ i, A i ∈ W) → A.det ≠ 0 →
        ∃ j : Fin m, PowerSeries.coeff j.val A.det ≠ 0) →
      Function.Injective (fun s : W => fun (i : Fin (r+1)) (j : Fin m) =>
        PowerSeries.coeff j.val (s.val i)) ∧
      Module.finrank ℂ W ≤ (r+1) * m) := by
  classical
  intro r m W hspan hdet
  let F : W →ₗ[ℂ] (Fin (r+1) → Fin m → ℂ) :=
    { toFun := fun s i j => PowerSeries.coeff j.val (s.val i)
      map_add' := by
        intro x y
        funext i j
        simp
      map_smul' := by
        intro c x
        funext i j
        simp [PowerSeries.coeff_smul] }
  have hinj : Function.Injective F := by
    intro s t h
    let x := s.val - t.val
    have hx : x ∈ W := W.sub_mem s.property t.property
    have hd (i : Fin (r+1)) : (PowerSeries.X : PowerSeries ℂ) ^ m ∣ x i := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro j hj
      rw [show x i = s.val i - t.val i by rfl, map_sub]
      exact sub_eq_zero.mpr (congrFun (congrFun h i) ⟨j, hj⟩)
    choose y hy using hd
    have hxy : x = (PowerSeries.X : PowerSeries ℂ) ^ m • y := funext hy
    apply Subtype.ext
    apply sub_eq_zero.mp
    change x = 0
    funext k
    have hz (S : Finset (Fin (r+1))) (hk : k ∉ S)
        (A : Matrix (Fin (r+1)) (Fin (r+1)) (PowerSeries ℂ))
        (ha : A k = x) (hw : ∀ i, i ∉ S → A i ∈ W) : A.det = 0 := by
      induction S using Finset.induction_on generalizing A with
      | empty =>
        by_contra hn
        obtain ⟨j, hj⟩ := hdet A (fun i => hw i (by simp)) hn
        apply hj
        have he : A = A.updateRow k ((PowerSeries.X : PowerSeries ℂ) ^ m • y) := by
          rw [← hxy, ← ha, Matrix.updateRow_eq_self]
        have hdiv : (PowerSeries.X : PowerSeries ℂ) ^ m ∣ A.det := by
          rw [he, Matrix.det_updateRow_smul]
          exact dvd_mul_right _ _
        exact PowerSeries.X_pow_dvd_iff.mp hdiv j.val j.isLt
      | insert i S hi ih =>
        have hki : k ≠ i := fun e => hk (by simp [e])
        have hkS : k ∉ S := fun e => hk (Finset.mem_insert_of_mem e)
        have hs : A i ∈ Submodule.span (PowerSeries ℂ) (W : Set (Fin (r+1) → PowerSeries ℂ)) := by
          rw [hspan]; exact Submodule.mem_top
        suffices hrow : ∀ v ∈ Submodule.span (PowerSeries ℂ) (W : Set (Fin (r+1) → PowerSeries ℂ)),
            (A.updateRow i v).det = 0 by
          simpa only [Matrix.updateRow_eq_self] using hrow (A i) hs
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          apply ih hkS _ (by rw [Matrix.updateRow_ne hki, ha])
          intro l hl
          by_cases hli : l = i
          · subst l; rw [Matrix.updateRow_self]; exact hv
          · rw [Matrix.updateRow_ne hli]
            exact hw l (by simp [hli, hl])
        | zero =>
          exact Matrix.det_eq_zero_of_row_eq_zero i (by simp)
        | add v w _ _ hv hw => rw [Matrix.det_updateRow_add, hv, hw, zero_add]
        | smul c v _ hv => rw [Matrix.det_updateRow_smul, hv, mul_zero]
    let O : Matrix (Fin (r+1)) (Fin (r+1)) (PowerSeries ℂ) := 1
    have ha := hz (Finset.univ.erase k) (by simp) (O.updateRow k x) Matrix.updateRow_self
      (by
        intro i hi
        have hi' : i = k := by by_contra e; exact hi (by simp [e])
        subst i; rw [Matrix.updateRow_self]; exact hx)
    have hh := Matrix.det_updateRow_sum O k x
    have hs : (∑ i, x i • O i) = x := by
      funext j
      simp [O, Finset.sum_apply, Matrix.one_apply]
    rw [hs, ha] at hh
    simpa [O] using hh.symm
  refine ⟨hinj, ?_⟩
  simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hinj
