import Conjectures.TriangleLogSaving.Wp03.Step
import Conjectures.TriangleLogSaving.Wp03.Discrete

noncomputable section
namespace WTot
open Finset
open scoped Classical

private lemma geomB (s : Finset ℕ) (X : ℝ) (hx : 0 ≤ X)
    (hs : ∀ j ∈ s, Y j ≤ X) : (∑ j ∈ s, Y j) ≤ 2*X := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h, sum_empty]
    positivity
  have ht : s ⊆ range (s.max' h + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_max' s j hj))
  refine (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (ypos i).le)).trans ?_
  have hm := hs _ (max'_mem s h)
  unfold Y at *
  rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1), pow_succ]
  linarith

private lemma bandEq (j m : ℕ) :
    band j m = Y m + ∑ r ∈ range 4, ∑ k ∈ Ico (2^m) (2^(m+1)), jump r j k := by
  unfold band flux
  rw [sum_add_distrib, sum_comm (s := Ico (2^m) (2^(m+1))) (t := range 4)]
  have hc : (2:ℕ)^(m+1) - 2^m = 2^m := by rw [pow_succ]; omega
  simp [sum_const,Nat.card_Ico,hc,Y]

private lemma bandsAux (h : B2) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ m, i ≤ f i) →
      (∑ i ∈ range (m+1), Y i * band (f i) m) ≤ C * (Y m)^2 * (1+(m:ℝ))^2 := by
  obtain ⟨C,hC,hb⟩ := discrete h
  refine ⟨2+4*C, by positivity, ?_⟩
  intro m f hf
  have hp := ypos m
  have hr (r : ℕ) (hr : r ∈ range 4) :
      (∑ i ∈ range (m+1), Y i * ∑ k ∈ Ico (2^m) (2^(m+1)), jump r (f i) k)
        ≤ C * Y m ^ 2 * (1+(m:ℝ))^2 :=
    hb m (fun i => delta r (f i)) (fun i _ => delta_mono r (f i))
      (fun i hi _ hk => delta_bound (mem_range.mp hr) hi (hf i hi) hk)
  have hs := geomB (range (m+1)) (Y m) hp.le (fun i hi =>
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [bandEq, mul_add, mul_sum, sum_add_distrib]
  rw [← sum_mul, sum_comm (s := range (m+1)) (t := range 4)]
  simp only [mul_sum] at hr
  refine (add_le_add (mul_le_mul_of_nonneg_right hs hp.le) (sum_le_sum hr)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  have ht : (1:ℝ) ≤ (1+(m:ℝ))^2 := one_le_pow₀ (by simp)
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (Y m))]

theorem bands (h : B2) :
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X → ∀ m : ℕ,
    (∑ j ∈ J X, Y j * band j m) ≤ C * (Y m^2 + X * Y m) * (1+(m:ℝ))^2 := by
  obtain ⟨C,hC,hb⟩ := bandsAux h
  refine ⟨2*C, by positivity, ?_⟩
  intro X hx m
  have hp := ypos m
  have ha : (∑ j ∈ (J X).filter (fun j => j ≤ m), Y j * band j m) ≤
      C * Y m ^ 2 * (1+(m:ℝ))^2 := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
      mul_nonneg (ypos j).le (band_nn j m))).trans (hb m id (fun _ _ => le_rfl))
    exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
  have hu (j : ℕ) (hj : m < j) : band j m ≤ C * Y m * (1+(m:ℝ))^2 := by
    have ht := single_le_sum (f := fun i => Y i * band j m)
      (fun i _ => mul_nonneg (ypos i).le (band_nn j m)) (mem_range.mpr (Nat.lt_succ_self m))
    have ht' := ht.trans (hb m (fun _ => j) (fun _ hi => hi.trans hj.le))
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht']
  have hg : (∑ j ∈ (J X).filter (fun j => ¬ j ≤ m), Y j) ≤ 2 * X := by
    refine geomB _ _ (by linarith) ?_
    intro j hj
    have hc := (mem_filter.mp (mem_filter.mp hj).1).2.2
    have ht : Real.log (Y j) ≤ Real.log X := by
      unfold Y
      rw [Real.log_pow]
      exact hc.le
    exact (Real.log_le_log_iff (ypos j) (by linarith : 0 < X)).mp ht
  rw [← sum_filter_add_sum_filter_not (J X) (fun j => j ≤ m)]
  refine (add_le_add ha (sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_left (hu j (lt_of_not_ge (mem_filter.mp hj).2)) (ypos j).le))).trans ?_
  rw [← sum_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg (by positivity))).trans ?_
  linarith only [show 0 ≤ C * Y m^2 * (1+(m:ℝ))^2 by positivity]

end WTot
