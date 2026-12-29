import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylDensity

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Discrete integration by parts for a product of root factors.
The second identity is the adjointness relation for the two root operators.
-/

variable {s : Finset L} {a d : L}

def slope (s : Finset L) (a b : L) : ℤ :=
  coeff (s.erase a) (b+a) - coeff (s.erase a) (b-a)

theorem slope_self (ha : a ∉ s) (b : L) :
    slope (insert a s) a b = coeff s (b+a) - coeff s (b-a) := by
  rw [slope, Finset.erase_insert ha]

theorem slope_insert (ha : a ∉ s) (hd : d ∈ s) (b : L) :
    slope (insert a s) d b = 2 * slope s d b - slope s d (b+a) - slope s d (b-a) := by
  have hn : a ≠ d := fun h => ha (h.symm ▸ hd)
  have he : a ∉ s.erase d := fun h => ha (Finset.mem_of_mem_erase h)
  unfold slope
  rw [Finset.erase_insert_of_ne hn, coeff_insert he, coeff_insert he,
    show b+d+a = b+a+d by abel, show b+d-a = b-a+d by abel,
    show b-d+a = b+a-d by abel, show b-d-a = b-a-d by abel]
  ring

theorem coeff_parts (s : Finset L) (c b : L) :
    ip c b * coeff s b = ∑ d ∈ s, ip c d * slope s d b := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [coeff_empty, Finset.sum_empty]
    by_cases h : b = 0
    · rw [h, ip_zero_right, zero_mul]
    · rw [ite_eq_right h,mul_zero]
  | @insert a s ha ih =>
    have h : (∑ d ∈ s, ip c d * slope (insert a s) d b) =
        2 * (∑ d ∈ s, ip c d * slope s d b) -
          (∑ d ∈ s, ip c d * slope s d (b+a)) -
          (∑ d ∈ s, ip c d * slope s d (b-a)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [slope_insert ha hd]
      ring
    rw [Finset.sum_insert ha, slope_self ha, h, coeff_insert ha, ← ih, ← ih, ← ih,
      ip_add_right, ip_sub_right]
    ring

theorem coeff_shift (ha : a ∈ s) (b : L) :
    slope s a b - coeff s b = slope s a (b+a) + coeff s (b+a) := by
  have h (c : L) : coeff s c =
      2 * coeff (s.erase a) c - coeff (s.erase a) (c+a) - coeff (s.erase a) (c-a) := by
    simpa only [Finset.insert_erase ha] using coeff_insert (Finset.notMem_erase a s) c
  rw [h b, h (b+a), slope, slope, add_sub_cancel_right]
  ring

theorem coeff_parts_cast (K : Type) [Field K] (s : Finset L) (b : L) :
    (ip b b : K) * (coeff s b : K) = ∑ a ∈ s, (ip a b : K) * (slope s a b : K) := by
  have h := congrArg (Int.cast (R := K)) (coeff_parts s b b)
  rw [Int.cast_mul, Int.cast_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.cast_mul,ip_comm]

theorem coeff_shift_cast (K : Type) [Field K] (ha : a ∈ s) (b : L) :
    (slope s a b : K) - (coeff s b : K) =
      (slope s a (b+a) : K) + (coeff s (b+a) : K) := by
  rw [← Int.cast_sub, ← Int.cast_add, coeff_shift ha]

end AQ.Weyl
