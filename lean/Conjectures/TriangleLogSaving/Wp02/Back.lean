import Conjectures.TriangleLogSaving.Wp02.Limit
import Conjectures.TriangleLogSaving.Wp02.Stack
import Conjectures.TriangleLogSaving.Wp02.Band
import Conjectures.TriangleLogSaving.Wp02.Change
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

private def major (X : ℝ) (M j : ℕ) : ℝ :=
  let k := ⌊logb 2 X⌋₊
  ∑ i ∈ Finset.range (k+M+1), (3/4:ℝ)^i * (stack (k-i) j + stack (k+i) j)

private theorem ma_nn (X : ℝ) (M j : ℕ) : 0 ≤ major X M j :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (add_nonneg (stack_nn _ _) (stack_nn _ _))

private theorem ma_tail (hrh : RiemannHypothesis) (h : ABound)
    (closeScale : ∀ {X : ℝ}, 16 ≤ X → ∀ m i : ℕ,
      m = ⌊logb 2 X⌋₊-i ∨ m = ⌊logb 2 X⌋₊+i →
      |log (Y (m+4)) - log X| ≤ (i:ℝ)+5 ∧ (∀ j ∈ J X, j ≤ m+i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X → ∀ M : ℕ, Wk (log X) (J X) (major X M) C := by
  obtain ⟨C,hC,hh⟩ := stackBound hrh (toA.mp h) logWeak
  have hD : 0 < geoC 4 := zero_lt_one.trans_le (geo_one 4)
  refine ⟨geoC 4 * (8*C),by positivity,?_⟩
  intro X hx M
  let k := ⌊logb 2 X⌋₊
  have hL := one_log hx
  have hl := zero_le_one.trans hL
  refine mix 4 hl (show 0 ≤ 8*C by positivity) (fun _ => Finset.range (k+M+1))
    (fun i j => stack (k-i) j + stack (k+i) j) ?_
  intro i
  obtain ⟨a,b⟩ := closeScale hx (k-i) i (Or.inl rfl)
  obtain ⟨c,d⟩ := closeScale hx (k+i) i (Or.inr rfl)
  have he := hh X (k-i) i hx hL a b
  have hf := hh X (k+i) i hx hL c d
  exact ((he.add hf hl (by positivity)).restrict (Finset.filter_subset _ _)).enlarge hl
    (le_of_eq (by ring))

theorem backward (hrh : RiemannHypothesis) (h : ABound)
    (closeScale : ∀ {X : ℝ}, 16 ≤ X → ∀ m i : ℕ,
      m = ⌊logb 2 X⌋₊-i ∨ m = ⌊logb 2 X⌋₊+i →
      |log (Y (m+4)) - log X| ≤ (i:ℝ)+5 ∧ (∀ j ∈ J X, j ≤ m+i))
    (gather : ∀ {X : ℝ}, 16 ≤ X → ∀ (M : ℕ) (f : ℕ → ℝ),
      (∀ m, 0 ≤ f m) → ∀ j ∈ J X,
      let k := ⌊logb 2 X⌋₊
      (∑ m ∈ Finset.range M, weight X m * (Y m ^ 2 * Y (j-m) * f m)) ≤
        4 * ∑ i ∈ Finset.range (k+M+1), (3/4:ℝ)^i * (f (k-i) + f (k+i))) : ZBound := by
  obtain ⟨D,hD,hd⟩ := ma_tail hrh h closeScale
  obtain ⟨K,hK,hk⟩ := logWeak
  obtain ⟨B,hB,hb⟩ := bandBound
  obtain ⟨C,hC,hc⟩ := toPrime hrh
  let T := max 1 (4*B)
  have ht : 1 ≤ T := le_max_left _ _
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hk0 : 0 < K := zero_lt_one.trans_le hK
  have hc0 : 0 < C := zero_lt_one.trans_le hC
  apply toZ.mpr
  refine ⟨1+C^2*(4*(K+T^2*D)),by exact le_add_of_nonneg_right (by positivity),?_⟩
  intro X hx
  obtain ⟨M,hp⟩ := hc X hx
  have hl := zero_le_one.trans (one_log hx)
  have hs := (hd X hx M).scale hl hD.le ht
  refine ((((hk X hx).add hs hl (by positivity)).scale hl (by positivity) hC).enlarge hl
    (le_add_of_nonneg_left zero_le_one)).mono ?_
  intro j hj
  refine (hp j hj).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hc0.le)
  calc
    _ ≤ B * ∑ m ∈ Finset.range M, weight X m * (Y m^2 * Y (j-m) * stack m j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro m hm
      exact (mul_le_mul_of_nonneg_left (hb m j) (weight_nn X m)).trans_eq (by unfold stack; ring)
    _ ≤ B * (4 * major X M j) :=
      mul_le_mul_of_nonneg_left (gather hx M (fun m => stack m j) (fun m => stack_nn m j) j hj) hB.le
    _ ≤ T * major X M j := by
      rw [← mul_assoc, mul_comm B]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (ma_nn _ _ _)

end WLo
