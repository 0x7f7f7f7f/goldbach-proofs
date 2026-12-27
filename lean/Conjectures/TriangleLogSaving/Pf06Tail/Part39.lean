import Conjectures.TriangleLogSaving.Pf06Tail.Part38

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

def driftSum (g : Table) (P : Finset ℕ) (r k : ℕ) :=
  ∑ j ∈ Ico r k, 2^j * drift g P j

def shiftSum (g : Table) (P Q : Finset ℕ) (r k : ℕ) :=
  ∑ j ∈ Ico r k, 2^j * shift g P Q j (ratio k j)

def bonusSum (g : Table) (P Q : Finset ℕ) (r k : ℕ) :=
  ∑ j ∈ Ico r k, 2^j * bonus g P Q j (ratio k j)

theorem drift_total (g : Table) (P : Finset ℕ) (h : r ≤ k) :
    (2:ℝ)^k * pair g P k = 2^r * pair g P r + driftSum g P r k := by
  rw [driftSum,← sub_eq_iff_eq_add',← sum_Ico_sub (fun j => 2^j * pair g P j) h]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,mul_assoc,pair_step]
  ring

theorem mixed_total (g : Table) (P Q : Finset ℕ) (h : r ≤ k) :
    (2:ℝ)^k * mixed g P Q k 1 = 2^r * mixed g P Q r (ratio k r) +
      (shiftSum g P Q r k + bonusSum g P Q r k) := by
  have m := sum_Ico_sub (fun j => 2^j * mixed g P Q j (ratio k j)) h
  rw [ratio_self] at m
  rw [← sub_eq_iff_eq_add',← m,shiftSum,bonusSum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,mul_assoc,ratio_step,mixed_exact g P Q j (ratio_pos k j).le]
  ring

theorem mixed_total_le (g : Table) (P Q : Finset ℕ) (h : r ≤ k) :
    2^r * mixed g P Q r (ratio k r) + shiftSum g P Q r k ≤
      2^k * mixed g P Q k 1 := by
  rw [mixed_total g P Q h,← add_assoc]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (bonus_pos g P Q _ (ratio_pos k j).le))

theorem peak_bound (g : Table) (P T : Finset ℕ) (h : r ≤ k) :
    (2:ℝ)^k * (2 * peak (row g k) P T) ≤ 2^r * pair g P r + driftSum g P r k := by
  rw [← drift_total g P h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold pair
  exact_mod_cast twice_peak_le_off (row g k) P T

theorem cap_bound (g : Table) (P : Finset ℕ) (z : ℕ)
    (h : r ≤ k) (n : (P.card:ℝ) ≤ 2^k) (l : P.card ≤ 128*cap (row g r) P z) :
    (P.card:ℝ)^2/32768 + shiftSum g (lo P z) (hi P z) r k ≤
      2^k * cap (row g k) P z :=
  (add_le_add_left (starting g P z r n l) _).trans
    ((mixed_total_le _ _ _ h).trans (mul_le_mul_of_nonneg_left
      (finish _ _ _ _).1 (by positivity)))

end Flow

end
end GoldbachResearchTail.PF06.Balance
