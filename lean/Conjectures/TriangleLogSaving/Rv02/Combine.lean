import Conjectures.TriangleLogSaving.Rv02.Screen

noncomputable section
namespace TriangleRv02
open MeasureTheory PrimeRows TriangleRv03 Finset
variable {K p j : ℕ} {d : ℕ → ℝ} {a b c f : Ph K}
    {t E L A B C J : ℝ} {θ R : ℂ → ℂ}

lemma sum_rect (K : ℕ) (u v w y : ℕ → ℝ) (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h₁ : ∀ j < K, |rect (u j) (v j) (w j) (y j)| ≤ X)
    (h₂ : ∀ j < K, 1 ≤ j → j+1 < K → |rect (u j) (v j) (w j) (y j)| ≤ Y) :
    |rect (∑ j ∈ range K, u j) (∑ j ∈ range K, v j)
      (∑ j ∈ range K, w j) (∑ j ∈ range K, y j)| ≤
      K * Y + 2*X := by
  have h₃ (j : ℕ) (hj : j ∈ range K) :
      |rect (u j) (v j) (w j) (y j)| ≤
        Y + (if j = 0 then X else 0) + (if j = K-1 then X else 0) := by
    have ht := mem_range.mp hj
    have hb := h₁ j ht
    split_ifs <;> first | linarith only [hx,hy,hb] | simpa using h₂ j ht (by omega) (by omega)
  have h₄ (i : ℕ) : (∑ j ∈ range K, if j = i then X else 0) ≤ X := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | exact hx
  simp only [rect,← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h₃).trans ?_)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [h₄ 0,h₄ (K-1)]

lemma rect_global (h : Pivot K p) (q : Package K t E L θ R A B C J)
    (hu : unitCost ≤ J) :
    FourBound p (modelMean K t E L θ R)
      (totalRate A B C J * Real.log K^16 * (2 + K * (p:ℝ)^(-(9/16):ℝ))) := by
  intro d a b c f ha hb hc hf hs
  have hx := totalRate_nn (B:=B) q.size q.inv q.charge
  have hn : 0 ≤ totalRate A B C J * Real.log K^16 := by positivity
  have hn' : 0 ≤ totalRate A B C J * Real.log K^16 * (p:ℝ)^(-(9/16):ℝ) := by positivity
  rw [q.mean_eq (ha.valid h), q.mean_eq (hb.valid h), q.mean_eq (hc.valid h),
    q.mean_eq (hf.valid h)]
  refine (sum_rect K (fun j => cellMean K t E L j θ R a)
    (fun j => cellMean K t E L j θ R b) (fun j => cellMean K t E L j θ R c)
    (fun j => cellMean K t E L j θ R f) _ _ hn hn' ?_ ?_).trans (le_of_eq (by ring))
  · intro j hj
    have h₁ : |cellMean K t E L j θ R a| ≤ twoCost K L A B C := (q.single hj (ha.valid h)).2
    have h₂ : |cellMean K t E L j θ R b| ≤ twoCost K L A B C := (q.single hj (hb.valid h)).2
    have h₃ : |cellMean K t E L j θ R c| ≤ twoCost K L A B C := (q.single hj (hc.valid h)).2
    have h₄ : |cellMean K t E L j θ R f| ≤ twoCost K L A B C := (q.single hj (hf.valid h)).2
    unfold rect
    rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [h₁,h₂,h₃,h₄,q.boundary]
  · exact fun j hj hl hr => rect_cell h q hu hj hl hr ha hb hc hf hs

lemma power_limit (h : Pivot K p) (n : ℕ) (hn : n ∈ Icc 1 K) :
    n.factorization p ≤ ⌊2 * Real.log K⌋₊ := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have h₀ : 2 ^ n.factorization p ≤ K :=
    (Nat.pow_le_pow_left h.prime.two_le _).trans
      ((Nat.le_of_dvd h₁ (Nat.ordProj_dvd n p)).trans h₂)
  have h₃ : (2:ℝ) ^ n.factorization p ≤ K := by exact_mod_cast h₀
  have h₄ := Real.log_le_log (by positivity) h₃
  rw [Real.log_pow] at h₄
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  apply Nat.le_floor
  have hs : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [hl]
  linarith only [h₄,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (n.factorization p))]

lemma per_level (h : Pivot K p) (q : Package K t E L θ R A B C J)
    (hu : unitCost ≤ J) (d : ℕ → ℝ) :
    |modelMean K t E L θ R (usual p d) - modelMean K t E L θ R (usual (p-1) d)| ≤
      3 * totalRate A B C J * Real.log K ^ 17 * (1 + K * (p:ℝ)^(-(9/16):ℝ)) := by
  have ht := switch_bound h (same_law h q) (rect_global h q hu) d _ (power_limit h)
  have hn := totalRate_nn (B:=B) q.size q.inv q.charge
  have hs := q.hp
  have hj : (⌊2 * Real.log K⌋₊:ℝ)+1 ≤ 3 * Real.log K := by
    linarith only [hs,Nat.floor_le (show 0 ≤ 2 * Real.log K by linarith)]
  have hr : 0 ≤ K * (p:ℝ)^(-(9/16):ℝ) := by positivity
  have hw : 0 ≤ totalRate A B C J * Real.log K^16 := by positivity
  have hh := ht.trans (mul_le_mul_of_nonneg_right hj
    (mul_nonneg hw (add_nonneg (by norm_num) hr)))
  linarith only [hh,mul_nonneg (mul_nonneg (zero_le_one.trans hs) hw) hr]

lemma differ (h : Pivot K p) (q : Package K t E L θ R A B C J)
    (hu : unitCost ≤ J) (d e : ℕ → ℝ) :
    let F := fun r => modelMean K t E L θ R (usual r d) - modelMean K t E L θ R (usual r e)
    |F p - F (p-1)| ≤
      6 * totalRate A B C J * Real.log K ^ 17 * (1 + K * (p:ℝ)^(-(9/16):ℝ)) := by
  have h₁ := abs_le.mp (per_level h q hu d)
  have h₂ := abs_le.mp (per_level h q hu e)
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end TriangleRv02
end
