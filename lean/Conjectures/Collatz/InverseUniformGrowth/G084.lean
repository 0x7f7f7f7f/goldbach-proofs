import Conjectures.Collatz.InverseUniformGrowth.G085
section
 



noncomputable section

namespace Ternary.Sync

open Critical Critical.Sparse

 
def lag (m l : ℕ) : ℝ :=
  (parents (m+l)).sup' (parents_nonempty _) (fun t => |W (m+l) t - W m t| / W m t)

theorem lag_attained (m l : ℕ) :
    ∃ t : Target, lag m l = |W (m+l) t - W m t| / W m t := by
  obtain ⟨t,_,he⟩ := Finset.exists_mem_eq_sup' (parents_nonempty (m+l))
    (fun t => |W (m+l) t - W m t| / W m t)
  exact ⟨t,he⟩

theorem lag_nonneg (m l : ℕ) : 0 ≤ lag m l := by
  obtain ⟨t,he⟩ := lag_attained m l
  rw [he]
  exact div_nonneg (abs_nonneg _) (W_pos m t).le

theorem lag_diff (m l : ℕ) (t : Target) :
    |W (m+l) t - W m t| ≤ lag m l * W m t := by
  apply (div_le_iff₀ (W_pos m t)).mp
  have hp := parent_congr (m+l) t
  have hq := hp.of_dvd (pow_dvd_pow (3:ℤ) (show m+1 ≤ m+l+1 by omega))
  rw [← W_periodic (m+l) _ _ hp,← W_periodic m _ _ hq]
  exact Finset.le_sup' (f := fun t => |W (m+l) t - W m t| / W m t) (parent_mem _ _)

theorem lag_le {m l : ℕ} {L : ℝ}
    (h : ∀ t, |W (m+l) t - W m t| ≤ L * W m t) : lag m l ≤ L := by
  obtain ⟨t,he⟩ := lag_attained m l
  rw [he]
  exact (div_le_iff₀ (W_pos m t)).mpr (h t)

theorem lag_one (m : ℕ) : lag m 1 = B m := by
  apply le_antisymm (lag_le (W_step m))
  obtain ⟨t,he⟩ := B_attained m
  rw [he,delta_abs]
  exact (div_le_iff₀ (W_pos m t)).mpr (lag_diff m 1 t)

theorem lag_bounded (h : MeanBounds) : ∃ K : ℝ, ∀ m l : ℕ, lag m l ≤ K := by
  obtain ⟨a,b,ha,hb⟩ := h
  have hp : 0 < b := (hb 0).upper_pos ha
  refine ⟨(b+b)/a,?_⟩
  intro m l
  apply lag_le
  intro t
  have hu : |W (m+l) t - W m t| ≤ b+b := by
    apply abs_sub_le_iff.mpr
    have h1 := hb (m+l) t
    have h2 := hb m t
    constructor <;> linarith
  refine hu.trans ?_
  calc
    _ = ((b+b)/a)*a := (div_mul_cancel₀ _ ha.ne').symm
    _ ≤ ((b+b)/a)*W m t := mul_le_mul_of_nonneg_left (hb m t).1 (by positivity)


 
theorem lag_antitone (l : ℕ) : Antitone (fun m => lag m l) := by
  intro m n hmn
  apply lag_le
  intro t
  have hp (y : Target) :
      (1:ℝ) * (W (m+l) y - W m y) ≤ lag m l * W m y := by
    rw [one_mul]
    exact (le_abs_self _).trans (lag_diff m l y)
  have hn (y : Target) :
      (-1:ℝ) * (W (m+l) y - W m y) ≤ lag m l * W m y := by
    rw [neg_one_mul]
    exact (neg_le_abs _).trans (lag_diff m l y)
  exact abs_le.mpr (by constructor <;> linarith only [gap_advance hmn hp t,gap_advance hmn hn t])

end Ternary.Sync
end
end
