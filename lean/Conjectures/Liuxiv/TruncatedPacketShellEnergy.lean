import Mathlib

theorem Conjectures.Liuxiv.TruncatedPacketShellEnergy : (∀ (r m : ℕ) (T : Fin r → ℕ) (w b : Fin r → ℝ)
    (c : Fin m → ℂ) (z : Fin m → Fin r → ℂ),
  (∀ j, 0 < w j ∧ 0 ≤ b j ∧ b j ≤ 1) →
  (∀ i j, w j * ‖z i j‖^2 ≤ b j) →
  let X := (j : Fin r) → Fin (T j + 1)
  let μ := fun x : X => ∏ j, w j ^ (x j).val
  let E := fun x : X => ∑ i, c i * ∏ j, z i j ^ (x j).val
  let D := fun (j : Fin r) (a : ℂ) =>
    if a = 1 then (T j + 1 : ℂ) else (1 - a ^ (T j + 1)) / (1 - a)
  let L := ∑ x : X, μ x * ‖E x‖^2
  (L : ℂ) = (∑ i, ∑ k, c i * star (c k) *
    ∏ j, D j ((w j : ℂ) * z i j * star (z k j))) ∧
  L ≤ (∑ i, ‖c i‖)^2 *
    ∏ j, if b j = 1 then (T j + 1 : ℝ) else (1 - b j)⁻¹) := by
  classical
  intro r m T w b c z hw hz X μ E D L
  let a := fun i k j => (w j : ℂ) * z i j * star (z k j)
  let M := fun j => if b j = 1 then (T j + 1 : ℝ) else (1 - b j)⁻¹
  have geom (j) (t : ℂ) : D j t = ∑ l : Fin (T j + 1), t^l.val := by
    rw [Fin.sum_univ_eq_sum_range]
    dsimp only [D]
    split_ifs with e
    · subst t
      simp
    · exact ((eq_div_iff (sub_ne_zero.mpr (Ne.symm e))).mpr (geom_sum_mul_neg t _)).symm
  have formula : (L:ℂ) = ∑ i, ∑ k, c i * star (c k) * ∏ j, D j (a i k j) := by
    calc
      _ = ∑ x : X, ∑ i, ∑ k, c i * star (c k) * ∏ j, (a i k j) ^ (x j).val := by
        dsimp only [L]
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
        change (μ x : ℂ) * (E x * (starRingEnd ℂ) (E x)) = _
        dsimp only [E, μ]
        rw [Complex.ofReal_prod, map_sum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_mul, map_prod, map_pow, Complex.ofReal_pow, a, mul_pow,
          Finset.prod_mul_distrib, starRingEnd_apply]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum]
        apply congrArg (c i * star (c k) * ·)
        simp_rw [geom]
        exact (Fintype.prod_sum (fun j (l : Fin (T j + 1)) => a i k j ^ l.val)).symm
  refine ⟨formula, ?_⟩
  have bound (i k j) : ‖D j (a i k j)‖ ≤ M j := by
    have h : ‖a i k j‖ ≤ b j := by
      simp only [a, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw j).1]
      nlinarith [hz i j, hz k j, mul_nonneg (hw j).1.le (sq_nonneg (‖z i j‖ - ‖z k j‖))]
    rw [geom, Fin.sum_univ_eq_sum_range]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ ≤ ∑ l ∈ Finset.range (T j + 1), b j ^ l := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h _
      _ ≤ M j := by
        dsimp only [M]
        split_ifs with he
        · simp [he]
        · have hlt := lt_of_le_of_ne (hw j).2.2 he
          rw [← one_div, le_div_iff₀ (sub_pos.mpr hlt), geom_sum_mul_neg]
          exact sub_le_self _ (pow_nonneg (hw j).2.1 _)
  calc
    L ≤ ‖(L:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∑ i, ∑ k, ‖c i‖ * ‖c k‖ * ∏ j, M j := by
      rw [formula]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro i _
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro k _
      rw [norm_mul, norm_mul, norm_star, norm_prod]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => bound i k j)) (by positivity)
    _ = _ := by
      rw [pow_two, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
