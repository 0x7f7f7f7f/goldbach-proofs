import Conjectures.TriangleLogSaving.Rv01.CLowMoment

noncomputable section
namespace TriangleRv01.Low
open Finset MeasureTheory
open scoped ComplexConjugate Classical
variable {ι D : Type} [Fintype ι] [Fintype D]

def piece (a : D → ℂ) (label : D → ℕ) (t : ℕ) (v : D) : ℂ :=
  if label v = t then a v else 0

private lemma piece_le {a : D → ℂ} {b : D → ℝ} (h : ∀ i, ‖a i‖ ≤ b i)
    (label : D → ℕ) (t : ℕ) {m : ℕ} (u : Fin m → D) :
    ‖∏ j, piece a label t (u j)‖ ≤ ∏ j, b (u j) := by
  rw [norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  unfold piece
  split
  · exact h _
  simpa only [norm_zero] using (norm_nonneg _).trans (h (u j))

private lemma pair_le {a : D → ℂ} {b : D → ℝ} (h : ∀ i, ‖a i‖ ≤ b i)
    (label : D → ℕ) {m : ℕ} (hm : 0 < m) (u v : Fin m → D) :
    (∑ t ∈ univ.image label,
      ((∏ j, piece a label t (u j)) * conj (∏ j, piece a label t (v j))).re) ≤
    ((∏ j, (b (u j):ℂ)) * conj (∏ j, (b (v j):ℂ))).re := by
  let i : Fin m := ⟨0,hm⟩
  rw [sum_eq_single_of_mem (label (u i)) (mem_image_of_mem _ (mem_univ _))]
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj,← Complex.ofReal_prod,← Complex.ofReal_prod,
      Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_le_mul (piece_le h label _ u) (piece_le h label _ v)
      (norm_nonneg _) ((norm_nonneg _).trans (piece_le h label (label (u i)) u))
  intro t _ ht
  have hz : (∏ j, piece a label t (u j)) = 0 :=
    prod_eq_zero (mem_univ i) (if_neg (Ne.symm ht))
  rw [hz,zero_mul,Complex.zero_re]

/-- At any fixed resolution all disjoint pieces together cost no more
than the complete positive majorant. -/
theorem major (d : D → ι → ℕ) {a : D → ℂ} {b : D → ℝ}
    (h : ∀ i, ‖a i‖ ≤ b i) (label : D → ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ t ∈ univ.image label, ∫ x, ‖poly d (piece a label t) x‖^(m*2) ∂Osc.cube ι) ≤
      ∫ x, ‖poly d (fun i => (b i:ℂ)) x‖^(m*2) ∂Osc.cube ι := by
  simp only [moment]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  by_cases he : (∑ j, d (u j)) = (∑ j, d (v j))
  · simp only [if_pos he]
    exact pair_le h label hm u v
  simp only [if_neg he, sum_const_zero, le_refl]

def price (d : D → ι → ℕ) (a : D → ℂ) (m : ℕ) (label : D → ℕ) (x : ι → ℝ) :=
  ∑ t ∈ univ.image label, ‖poly d (piece a label t) x‖^(m*2)

lemma price_ct (d : D → ι → ℕ) (a : D → ℂ) (m : ℕ) (label : D → ℕ) :
    Continuous (price d a m label) :=
  continuous_finsetSum _ fun _ _ => (poly_ct _ _).norm.pow _

lemma price_int (d : D → ι → ℕ) {a : D → ℂ} {b : D → ℝ}
    (h : ∀ i, ‖a i‖ ≤ b i) (label : D → ℕ) {m : ℕ} (hm : 0 < m) :
    (∫ x, price d a m label x ∂Osc.cube ι) ≤
      ∫ x, ‖poly d (fun i => (b i:ℂ)) x‖^(m*2) ∂Osc.cube ι := by
  unfold price
  have hi (t : ℕ) : Integrable (fun x => ‖poly d (piece a label t) x‖^(m*2)) (Osc.cube ι) :=
    Osc.cube_int ((poly_ct d (piece a label t)).norm.pow _)
  rw [integral_finsetSum _ fun t _ => hi t]
  exact major d h label hm

lemma price_nn (d : D → ι → ℕ) (a : D → ℂ) (m : ℕ) (label : D → ℕ) (x : ι → ℝ) :
    0 ≤ price d a m label x :=
  sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

lemma price_at (d : D → ι → ℕ) (a : D → ℂ) {m : ℕ} (hm : 0 < m)
    (label : D → ℕ) (x : ι → ℝ) (t : ℕ) :
    ‖poly d (piece a label t) x‖^(m*2) ≤ price d a m label x := by
  by_cases ht : t ∈ univ.image label
  · exact single_le_sum (f := fun u => ‖poly d (piece a label u) x‖^(m*2))
      (fun _ _ => pow_nonneg (norm_nonneg _) _) ht
  have hz (i : D) : piece a label t i = 0 :=
    if_neg (fun he => ht (mem_image.mpr ⟨i,mem_univ _,he⟩))
  have h : m*2 ≠ 0 := by omega
  simpa only [poly,hz,zero_mul,sum_const_zero,norm_zero,zero_pow h] using price_nn d a m label x
end TriangleRv01.Low
