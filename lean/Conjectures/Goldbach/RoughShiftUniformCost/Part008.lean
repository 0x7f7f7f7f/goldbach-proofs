import Conjectures.Goldbach.RoughShiftUniformCost.Part006

/-! 去掉素数对数权。只把小于等于门槛的反射素数计入误差。 -/

namespace UniformCostResearch.RoughShift
open Finset ArithmeticFunction Real
noncomputable section

def reflected (N : ℕ) : Finset ℕ := (rough N).filter fun m => (N-m).Prime

def slice (B : Finset ℕ) (a b : ℕ) : Finset ℕ := B.filter fun m => a ≤ m ∧ m < b

theorem rough_range {N m : ℕ} (h : m ∈ rough N) : 2 ≤ m ∧ m < N := by
  classical
  exact mem_Ico.mp (mem_filter.mp h).1

theorem bad_subset (N : ℕ) : bad N ⊆ reflected N := by
  intro m hm
  exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.2⟩

theorem Majorant.weighted_nonneg {N D p : ℕ} {w : ℕ → ℝ}
    (hw : Majorant N D w) (hp : p < N) : 0 ≤ weighted N D w p :=
  mul_nonneg vonMangoldt_nonneg (hw.nonneg _ (by omega))

theorem reflected_small {N : ℕ} {S : Finset ℕ} {Q : ℝ}
    (hs : S ⊆ reflected N) (hq : 0 ≤ Q) :
    ((S.filter (fun m => ((N-m:ℕ):ℝ) ≤ Q)).card : ℝ) ≤ Q := by
  have c : (S.filter (fun m => ((N-m:ℕ):ℝ) ≤ Q)).card ≤ (Icc 1 ⌊Q⌋₊).card := by
    apply card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨h,hq'⟩ := mem_filter.mp hm
      have hp := (mem_filter.mp (hs h)).2
      exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hq'⟩
    · intro i hi j hj he
      have hi' := rough_range (mem_filter.mp (hs (mem_filter.mp hi).1)).1
      have hj' := rough_range (mem_filter.mp (hs (mem_filter.mp hj).1)).1
      dsimp at he
      omega
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at c
  exact (Nat.cast_le.mpr c).trans (Nat.floor_le hq)

theorem weighted_lower {N D x y : ℕ} {w : ℕ → ℝ} {S : Finset ℕ} {Q : ℝ}
    (hw : Majorant N D w) (hs : S ⊆ reflected N) (hq : 1 ≤ Q) (hy : y < N)
    (hxy : ∀ m ∈ S, x < N-m ∧ N-m ≤ y) :
    (S.card:ℝ) * log Q ≤
      ∑ p ∈ Ico (x+1) (y+1), weighted N D w p + Q * log Q := by
  have ha : ∑ m ∈ S, weighted N D w (N-m) ≤
      ∑ p ∈ Ico (x+1) (y+1), weighted N D w p := by
    have inj : Set.InjOn (fun m => N-m) S := by
      intro i hi j hj he
      have hi' := rough_range (mem_filter.mp (hs hi)).1
      have hj' := rough_range (mem_filter.mp (hs hj)).1
      dsimp at he
      omega
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
      exact mem_Ico.mpr ⟨(hxy m hm).1,Nat.lt_succ_of_le (hxy m hm).2⟩
    · exact fun p hp _ => hw.weighted_nonneg (by have := mem_Ico.mp hp; omega)
  have hb := mul_le_mul_of_nonneg_right (reflected_small hs (zero_le_one.trans hq))
    (log_nonneg hq)
  apply le_trans _ (add_le_add ha hb)
  simp only [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hr,hp⟩ := mem_filter.mp (hs hm)
  have h := rough_range hr
  split
  · exact le_add_of_nonneg_left (hw.weighted_nonneg (by omega))
  · rename_i hq'
    rw [weighted,Nat.sub_sub_self h.2.le,vonMangoldt_apply_prime hp,add_zero]
    have hl := log_le_log (zero_lt_one.trans_le hq) (le_of_not_ge hq')
    exact hl.trans (le_mul_of_one_le_right ((log_nonneg hq).trans hl) (hw.one_le _ hr))

/-- 界对任意自然数端点有效。覆盖靠近零、越过 N 以及空窗口的情形。 -/
theorem slice_upper {N D : ℕ} {w : ℕ → ℝ} {B : Finset ℕ} {E Q V : ℝ}
    (hn : 1 ≤ N) (hd : D ≤ N) (hE : 0 ≤ E) (hap : APControl N E)
    (hw : Majorant N D w) (hb : B ⊆ reflected N) (hq : 1 ≤ Q)
    (hv : 0 ≤ V) (hv' : density D w ≤ V) (a b : ℕ) :
    ((slice B a b).card:ℝ) * log Q ≤ ((b-a:ℕ):ℝ) * V + 2 * D * E + Q * log Q := by
  let x := N - max b 1
  let y := N - max (min a b) 1
  have hy : y < N := by dsimp [y]; omega
  have hxy : x ≤ y := by dsimp [x,y]; omega
  have hl : y-x ≤ b-a := by dsimp [x,y]; omega
  have hs : slice B a b ⊆ reflected N := (filter_subset _ _).trans hb
  have hi : ∀ m ∈ slice B a b, x < N-m ∧ N-m ≤ y := by
    intro m hm
    have := (mem_filter.mp hm).2
    have := rough_range (mem_filter.mp (hs hm)).1
    dsimp [x,y]
    omega
  refine (weighted_lower hw hs hq hy hi).trans (add_le_add_left ?_ _)
  apply (weighted_upper hxy hy.le hd hE hap hw).trans
  apply add_le_add_left
  rw [← Nat.cast_sub hxy]
  exact (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hv)

end
end UniformCostResearch.RoughShift
