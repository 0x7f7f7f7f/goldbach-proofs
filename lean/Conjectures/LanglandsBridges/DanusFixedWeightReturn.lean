import Mathlib

theorem Conjectures.LanglandsBridges.DanusFixedWeightReturn : (by
  classical
  exact
    ∀ (k I L : Type) [Field k] [Fintype I] [DecidableEq I] [AddCommGroup L]
      (w : I → L) (α : L ≃+ L) (T : Matrix I I k),
      (∀ x, α x = x → x = 0) →
      (∀ i j, T i j ≠ 0 → w i = α (w j)) →
      let S := fun A : Matrix I I k => ∑ s : Finset I,
        if ∑ i ∈ s, w i = 0 then (-1 : k) ^ s.card * (A.submatrix
          (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det else 0
      (∀ s : Finset I, (∑ i ∈ s, w i) ≠ 0 →
        (T.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det = 0) ∧
      S T = (1 - T).det) := by
  classical
  intro k I L _ _ _ _ w α T hα hw S
  have hdet (s : Finset I) (hs : (∑ i ∈ s, w i) ≠ 0) :
      (T.submatrix (fun i : s => i.val) (fun i : s => i.val)).det = 0 := by
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    have hprod : (∏ i : s, T (σ i).val i.val) = 0 := by
      by_contra hp
      have hterm (i : s) : T (σ i).val i.val ≠ 0 := by
        intro he
        exact hp (Finset.prod_eq_zero (Finset.mem_univ i) he)
      apply hs
      apply hα
      rw [← Finset.sum_attach, map_sum]
      calc
        (∑ i : s, α (w i.val)) = ∑ i : s, w (σ i).val :=
          Finset.sum_congr rfl fun i _ => (hw _ _ (hterm i)).symm
        _ = ∑ i : s, w i.val := Equiv.sum_comp σ (fun i : s => w i.val)
    simp only [Matrix.submatrix_apply, hprod, smul_zero]
  refine ⟨hdet,?_⟩
  rw [sub_eq_add_neg,add_comm]
  change S T = Matrix.detRowAlternating ((-T).row + (1 : Matrix I I k).row)
  rw [AlternatingMap.map_add_univ]
  unfold S
  apply Finset.sum_congr rfl
  intro s _
  change _ = (Matrix.of (s.piecewise (-T).row (1 : Matrix I I k).row)).det
  rw [Matrix.det_piecewise_one_eq_submatrix_det]
  change _ = (-(T.submatrix (fun i : s => i.val) (fun i : s => i.val))).det
  rw [Matrix.det_neg,Fintype.card_coe]
  split_ifs with h
  · rfl
  · rw [hdet s h,mul_zero]
