import Mathlib

namespace UzPick
open Finset
open scoped Classical
noncomputable section

variable {r : ℕ} {W : Finset ℕ} {K : ℝ}

private def block (a : Fin (r+1) → ℕ → ℝ) (u : Fin (r+1) → ↥W) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Matrix.of fun i j => a i (u j).val

private lemma nonsingular (a : Fin (r+1) → ℕ → ℝ)
    (h : ∀ v : Fin (r+1) → ℝ, (∀ n ∈ W, |∑ i, v i * a i n| ≤ 1) → ∀ i, |v i| ≤ K) :
    ∃ u : Fin (r+1) → ↥W, (block a u).det ≠ 0 := by
  let A : Matrix (Fin (r+1)) ↥W ℝ := Matrix.of fun i n => a i n.val
  have hA : LinearIndependent ℝ A.row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro v hv i
    by_contra hne
    have hz (n : ℕ) (hn : n ∈ W) : ∑ j, v j * a j n = 0 := by
      have ht := congrFun hv (⟨n,hn⟩ : ↥W)
      simpa [A, Matrix.row, Finset.sum_apply] using ht
    let c := (K+1)/v i
    have hbound := h (fun j => c*v j) (by
      intro n hn
      simp only [mul_assoc, ← mul_sum, hz n hn, mul_zero, abs_zero, zero_le_one]) i
    have he : c * v i = K+1 := div_mul_cancel₀ _ hne
    rw [he] at hbound
    linarith [le_abs_self (K+1)]
  have hr : Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) = r+1 := by
    rw [← Matrix.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix hA, Fintype.card_fin]
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
  rw [hr] at hex
  obtain ⟨v,hv,_,hli⟩ := hex
  choose u hu using hv
  have he : (block a u).col = v := by
    funext j
    exact hu j
  have hi : LinearIndependent ℝ (block a u).col := he.symm ▸ hli
  exact ⟨u, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hi)).ne_zero⟩

private lemma inverse_bound (a : Fin (r+1) → ℕ → ℝ)
    (h : ∀ v : Fin (r+1) → ℝ, (∀ n ∈ W, |∑ i, v i * a i n| ≤ 1) → ∀ i, |v i| ≤ K)
    (u : Fin (r+1) → ↥W) (hu : IsUnit (block a u).det)
    (hm : ∀ v : Fin (r+1) → ↥W, |(block a v).det| ≤ |(block a u).det|) :
    ∀ i j, |(block a u)⁻¹ i j| ≤ K := by
  let B := block a u
  intro i
  refine h (fun j => B⁻¹ i j) ?_
  intro n hn
  let v := fun j => a j n
  let w := Function.update u i (⟨n,hn⟩ : ↥W)
  have he : B.updateCol i v = block a w := by
    ext j k
    by_cases hki : k = i
    · subst k
      simp [w, v, block]
    · simp [Matrix.updateCol_ne hki, w, Function.update_of_ne hki, B, block]
  have detEq : B.det * (B⁻¹.mulVec v) i = (block a w).det := by
    have ht := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B v hu) i
    rw [Matrix.cramer_apply, he] at ht
    exact ht
  change |(B⁻¹.mulVec v) i| ≤ 1
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (show B.det ≠ 0 from hu.ne_zero))
  rw [← abs_mul, detEq, mul_one]
  exact hm w

private lemma block_bound (B : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (hB : IsUnit B.det) (hK : 0 < K) (hi : ∀ i j, |B⁻¹ i j| ≤ K)
    (x : Fin (r+1) → ℝ) :
    Real.sqrt (∑ j, (x j)^2) ≤ ((r:ℝ)+1)^2 * K * Real.sqrt (∑ i, (B.mulVec x i)^2) := by
  let y := B.mulVec x
  let R := Real.sqrt (∑ i, (y i)^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hy (i : Fin (r+1)) : |y i| ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hx : B⁻¹.mulVec y = x := by
    unfold y
    rw [Matrix.mulVec_mulVec, B.nonsing_inv_mul hB, Matrix.one_mulVec]
  let C := ((r:ℝ)+1) * K * R
  have hC : 0 ≤ C := by unfold C; positivity
  have hp (j : Fin (r+1)) : |x j| ≤ C := by
    calc
      |x j| = |∑ i, B⁻¹ j i * y i| := congrArg abs (congrFun hx.symm j)
      _ ≤ ∑ i, |B⁻¹ j i * y i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (r+1), K * R := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hi j i) (hy i) (abs_nonneg _) hK.le
      _ = C := by simp [C, mul_assoc]
  change Real.sqrt (∑ j, (x j)^2) ≤ ((r:ℝ)+1)^2 * K * R
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    ∑ j, (x j)^2 ≤ ∑ _j : Fin (r+1), C^2 := by
      refine sum_le_sum fun j _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp j) 2
    _ = ((r:ℝ)+1) * C^2 := by simp
    _ ≤ ((r:ℝ)+1)^2 * C^2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by decide)) (sq_nonneg _)
    _ = (((r:ℝ)+1)^2 * K * R)^2 := by unfold C; ring

theorem pick (r : ℕ) (W : Finset ℕ) (a : Fin (r+1) → ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (h : ∀ v : Fin (r+1) → ℝ, (∀ n ∈ W, |∑ i, v i * a i n| ≤ 1) → ∀ i, |v i| ≤ K) :
    ∃ M : Finset ℕ, M ⊆ W ∧ M.card = r+1 ∧ ∀ y : ℕ → ℝ,
      Real.sqrt (∑ n ∈ M, (y n)^2) ≤
        ((r:ℝ)+1)^2 * K * Real.sqrt (∑ i : Fin (r+1), (∑ n ∈ M, a i n * y n)^2) := by
  obtain ⟨v,hv⟩ := nonsingular a h
  obtain ⟨u,_,hm⟩ := exists_max_image univ
    (fun t : Fin (r+1) → ↥W => |(block a t).det|) ⟨v,mem_univ v⟩
  have hn : (block a u).det ≠ 0 :=
    abs_pos.mp ((abs_pos.mpr hv).trans_le (hm v (mem_univ v)))
  let f := fun i => (u i).val
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    exact hn (Matrix.det_zero_of_column_eq hij (fun l => congrArg (a l) he))
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro n hn'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn'
    exact (u i).property
  · rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  · intro y
    simp only [sum_image hf.injOn]
    have hu := isUnit_iff_ne_zero.mpr hn
    exact block_bound (block a u) hu hK (inverse_bound a h u hu (fun t => hm t (mem_univ t)))
      (fun i => y (f i))

end
end UzPick
