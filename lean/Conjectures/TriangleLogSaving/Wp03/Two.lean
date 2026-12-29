import Conjectures.TriangleLogSaving.Wp03.Defs
import Conjectures.TriangleLogSaving.D02dV2

/- Adapted from kamyururi's TriangleLogSaving.D02dV2,
   especially ZLayer.levels_bound, using direct dyadic control on each row. -/
noncomputable section
namespace WTot
open Finset ZLayer
open ZUpper (Jc)

private lemma gridTotal (N : ℕ) : (∑ r ∈ rows N, grid N r) ≤ 2*N := by
  refine (sum_le_sum_of_subset_of_nonneg (show rows N ⊆ range N from filter_subset _ _)
    (fun r _ _ => show 0 ≤ grid N r by unfold grid; positivity)).trans ?_
  simp only [grid, div_eq_mul_inv, ← inv_pow, ← mul_sum]
  rw [geom_sum_eq (by norm_num : (2:ℝ)⁻¹ ≠ 1)]
  have hh : ((2:ℝ)⁻¹ ^ N - 1) / ((2:ℝ)⁻¹ - 1) ≤ 2 := by
    have : 0 ≤ (2:ℝ)⁻¹ ^ N := by positivity
    rw [div_le_iff_of_neg (by norm_num : (2:ℝ)⁻¹ - 1 < 0)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]

private lemma crossTwo {N : ℕ} (hn : 2 ≤ N) (k : ℕ) {D : ℝ} (hD : 0 < D)
    (hr : ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ,
      (∑ i ∈ (range k).filter (fun i : ℕ => (2:ℝ)^i ≤ X),
        Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤ D * X * (Real.log (2*X))^2) :
    (∑ i ∈ range k, ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ)) ≤
       50*D*N*Real.log N^2 := by
  rw [cross]
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  apply (sum_le_sum (fun r hh => hr (grid N r) (mem_filter.mp hh).2 k)).trans
  calc
    _ ≤ ∑ r ∈ rows N, D * grid N r * (25*Real.log N^2) := by
      refine sum_le_sum fun r hh => ?_
      have hx : 2 ≤ grid N r := (mem_filter.mp hh).2
      exact mul_le_mul_of_nonneg_left (log_bound hn' (by linarith) (by linarith [grid_le N r]))
        (mul_nonneg hD.le (by linarith))
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (gridTotal N) hD.le) (sq_nonneg (Real.log N))]

private lemma levelsTwo {N k : ℕ} (hn : 2 ≤ N) (hk : 2^k ≤ N)
    {C : ℝ} (hC : 0 < C) (he : EdgeControl C) {D : ℝ} (hD : 0 < D)
    (hr : ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ,
      (∑ i ∈ (range k).filter (fun i : ℕ => (2:ℝ)^i ≤ X),
        Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤ D * X * (Real.log (2*X))^2) :
    (∑ i ∈ range (k+1), mass err N (2^i)/(2*(2:ℝ)^i)) ≤
       2500*C*N*Real.log N^2 + 50*D*N*Real.log N^2 := by
  have hm (i : ℕ) (hi : i ∈ range (k+1)) :
      mass err N (2^i)/(2*(2:ℝ)^i) ≤ 1250*C*(2:ℝ)^i*Real.log N^2 +
        ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ) := by
    have hip : 2^i ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      mass_bound hC he hn (Nat.one_le_two_pow (n:=i)) hip
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ (crossTwo hn (k+1) hD hr)
  have hgeom : (∑ i ∈ range (k+1), (2:ℝ)^i) ≤ 2*N := by
    have hk' : (2:ℝ)^k ≤ N := by exact_mod_cast hk
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    linarith
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hgeom hC.le]

private lemma diffTwo (h x : ℕ) : (∑ n ∈ Ioc (x-h) x, z n) = diff err h x := by
  have he : Icc 1 x = Icc 1 (x-h) ∪ Ioc (x-h) x := by
    ext t
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (x-h)) (Ioc (x-h) x) := by
    rw [disjoint_left]
    simp only [mem_Icc, mem_Ioc]
    omega
  change _ = (∑ n ∈ Icc 1 x, z n) - ∑ n ∈ Icc 1 (x-h), z n
  rw [he, sum_union hd]
  ring

private lemma transferTwo (m i : ℕ) (hi : i ≤ m) :
    A m (m-i) ≤ 2 / ((2^m : ℕ):ℝ) * (mass err (2^m) (2^i)/(2*(2:ℝ)^i)) := by
  unfold A
  dsimp only
  rw [show m-(m-i) = i by omega]
  simp only [diffTwo,Nat.cast_pow,Nat.cast_ofNat]
  have hm : (∑ x ∈ Ico 1 (2^m), diff err (2^i) x ^ 2) ≤ mass err (2^m) (2^i) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact mem_range.mpr (lt_trans (mem_Ico.mp hx).2 (Nat.lt_succ_self _))
    · exact fun _ _ _ => sq_nonneg _
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_
  field_simp

theorem two (hrh : RiemannHypothesis)
    (hr : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ,
      (∑ i ∈ (Finset.range k).filter (fun i : ℕ => (2:ℝ)^i ≤ X),
        ZUpper.Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤ C * X * (Real.log (2*X))^2) : B2 := by
  obtain ⟨C,hC,he⟩ := ZUpper.edge (ZUpper.jlarge hrh)
  obtain ⟨D,hD,hd⟩ := hr
  refine ⟨5000*C + 100*D, by positivity, ?_⟩
  intro m hm
  have hn : 2 ≤ (2:ℕ)^m :=
    (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := levelsTwo (k:=m) hn le_rfl hC he hD hd
  rw [← sum_range_reflect (A m) (m+1)]
  simp only [Nat.add_sub_cancel]
  refine (sum_le_sum (fun i hi => transferTwo m i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

end WTot
