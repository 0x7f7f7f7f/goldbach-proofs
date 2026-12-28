import Conjectures.TriangleLogSaving.Zh08.Defs

open MeasureTheory Finset
noncomputable section
namespace MoveEight

variable {d : ℕ}

theorem gather (J : Finset ℕ) (f : ℕ → Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℤ) → ℕ → ℂ) (S : Finset (Fin d)) (E : Finset (Fin d → ℤ))
    (joint : ∀ j ∈ J, ∀ i p r, IntegrableOn (cost (f j i) p) (Set.Icc 0 r))
    (din : ∀ j ∈ J, ∀ i p u, IntegrableOn (diff (f j i) p u) (B d))
    (hyp : ∀ j ∈ J, ∀ i, ∑ k ∈ E, ‖four (f j i) k‖^2 ≤
      ∑ p ∈ S, ((p.val:ℝ)/2) * (∫ u in Set.Icc (0:ℝ) (2/(p.val:ℝ)), cost (f j i) p u))
    (hdir : ∀ j ∈ J, ∀ k, ‖c k j‖^2 ≤ ∑ i, ‖four (f j i) k‖^2) :
    ∑ k ∈ E, ∑ j ∈ J, ‖c k j‖^2 ≤
      ∑ p ∈ S, ((p.val:ℝ)/2) *
        (∫ u in Set.Icc (0:ℝ) (2/(p.val:ℝ)), ∫ x in B d, ∑ j ∈ J, ∑ i, diff (f j i) p u x) := by
  have eq (p : Fin d) (u : ℝ) :
      (∫ x in B d, ∑ j ∈ J, ∑ i, diff (f j i) p u x) = ∑ j ∈ J, ∑ i, cost (f j i) p u := by
    rw [integral_finsetSum J (fun j hj => integrable_finsetSum _
      (fun i _ => din j hj i p u))]
    refine sum_congr rfl fun j hj => ?_
    exact integral_finsetSum _ (fun i _ => din j hj i p u)
  have eq' (p : Fin d) (r : ℝ) :
      (∫ u in Set.Icc (0:ℝ) r, ∫ x in B d, ∑ j ∈ J, ∑ i, diff (f j i) p u x) =
        ∑ j ∈ J, ∑ i, ∫ u in Set.Icc (0:ℝ) r, cost (f j i) p u := by
    simp_rw [eq p]
    rw [integral_finsetSum J (fun j hj => integrable_finsetSum _
      (fun i _ => joint j hj i p r))]
    exact sum_congr rfl fun j hj => integral_finsetSum _ (fun i _ => joint j hj i p r)
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ J, ∑ i, ∑ k ∈ E, ‖four (f j i) k‖^2 := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm (s := univ)]
      exact sum_le_sum fun k _ => hdir j hj k
    _ ≤ ∑ j ∈ J, ∑ i, ∑ p ∈ S, ((p.val:ℝ)/2) *
          (∫ u in Set.Icc (0:ℝ) (2/(p.val:ℝ)), cost (f j i) p u) :=
      sum_le_sum fun j hj => sum_le_sum fun i _ => hyp j hj i
    _ = _ := by
      simp_rw [eq', mul_sum]
      rw [sum_comm (s := S)]
      exact sum_congr rfl fun j _ => sum_comm
end MoveEight
